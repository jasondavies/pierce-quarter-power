#!/usr/bin/env python3
"""Build the pinned project, audit its declarations and optionally replay the proofs.

The export roots include the primitives used by Lake's comparator. The command
lines follow Lake/CLI/Check.lean in Lean 4.35.0.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
THEOREMS = (
    "PierceQuarter.P_sharp",
    "PierceQuarter.visits_sharp",
    "PierceQuarter.P_le_quarter",
    "PierceQuarter.visits_le",
    "PierceQuarter.exists_run",
    "PierceQuarter.unique_run",
    "PierceQuarter.quarter_power",
    "PierceQuarter.dyadic",
    "PierceQuarter.uniform",
    "PierceQuarter.local_bound",
)
DEFINITIONS = (
    "PierceQuarter.Run", "PierceQuarter.P", "PierceQuarter.orb",
    "PierceQuarter.step", "PierceQuarter.visits",
)
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
PRIMITIVES = (
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div",
    "Nat.mod", "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor",
    "Nat.shiftLeft", "Nat.shiftRight", "String.ofList", "Char.ofNat",
    "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam",
)


def inspect(path):
    """Check the declarations, not just occurrences of the requested names."""
    names = {0: ()}
    declared = {"thm": set(), "axiom": set(), "def": set()}
    records = tuple(f'"{k}":'.encode() for k in ("in", *declared))
    with path.open("rb") as stream:
        meta = json.loads(next(stream))["meta"]
        if meta["lean"]["githash"] != LEAN_COMMIT:
            raise SystemExit("Unexpected Lean version in the export")
        for line in stream:
            # Expression and universe nodes account for most of the file.
            if not any(k in line for k in records):
                continue
            node = json.loads(line)
            if "in" in node:
                name = node.get("str") or node["num"]
                names[node["in"]] = names[name["pre"]] + (name.get("str", name.get("i")),)
            for kind in declared.keys() & node.keys():
                declared[kind].add(names[node[kind]["name"]])
    for kind, items in (("thm", THEOREMS), ("def", DEFINITIONS)):
        for item in items:
            if tuple(item.split(".")) not in declared[kind]:
                raise SystemExit(f"Export missing {kind} {item}")
    if declared["axiom"] != {tuple(a.split(".")) for a in AXIOMS}:
        raise SystemExit(f"Unexpected axiom set {declared['axiom']}")
    print(f"Export size {path.stat().st_size:,} bytes.")
    print("Counts of theorems, axioms and definitions", {k: len(v) for k, v in declared.items()})
    print(f"Export contains all {len(THEOREMS)} theorems and {len(DEFINITIONS)} definitions.")
    print(f"The only axioms are {', '.join(AXIOMS)}.", flush=True)


def run(*args, **kwargs):
    subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def cache_modules():
    """Request just the imports used by the project and their dependency closure."""
    sources = [*ROOT.glob("*.lean"), *(ROOT / "PierceQuarter").glob("*.lean")]
    names = {mod for path in sources for mod in re.findall(
        r"^(?:public )?import (Mathlib(?:\.\w+)*)$", path.read_text(encoding="utf-8"), re.M)}
    if not names:
        raise SystemExit("No Mathlib roots found")
    return sorted(names)


def check_revisions():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    for package in manifest["packages"]:
        name = package["name"]
        directory = ROOT / manifest["packagesDir"] / name
        if not (directory / ".git").exists():
            raise SystemExit(f"Missing dependency checkout at {directory}")
        rev = output("git", "-C", directory, "rev-parse", "HEAD")
        if rev != package["rev"]:
            raise SystemExit(f"{name} has revision {rev}, expected {package['rev']}")
        if output("git", "-C", directory, "status", "--porcelain"):
            raise SystemExit(f"Local changes in the checkout of {name}")
        print(f"{name} {rev}", flush=True)


def replay():
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True)
    tools = Path(prefix.strip()) / "bin"
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        export = Path(tmp) / "proofs.ndjson"
        print("Exporting theorem dependencies...", flush=True)
        with export.open("wb") as stream:
            run("lake", "env", tools / "leanexport", "Solution",
                "--", *PRIMITIVES, *THEOREMS, stdout=stream)
        inspect(export)
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps({
            "use_stdin": False,
            "export_file_path": str(export),
            "permitted_axioms": AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "num_threads": 4,
            "nat_extension": True,
            "string_extension": True,
        }), encoding="utf-8")
        for name, args in (
            ("leanchecker", ["--silent", "--from-export", export]),
            ("leanchecker-paranoid", ["--silent", "--from-export", export]),
            ("nanoda_bin", [config]),
            ("con-ron", [export]),
            ("con-leche", [export]),
            ("lean4lean", ["--import", export]),
        ):
            print(f"Running {name}...", flush=True)
            run(tools / name, *args)
            print(f"{name} accepted the export.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-cache", action="store_true",
                        help="skip lake exe cache get (use prepared dependencies)")
    parser.add_argument("--replay", action="store_true",
                        help="also export theorems and run all six bundled checkers")
    parser.add_argument("--comparator", action="store_true",
                        help="also compare with the independent Challenge in the Lake sandbox")
    args = parser.parse_args()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        os.environ.pop(key, None)
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    version = output("lean", "--version")
    print(version, flush=True)
    if LEAN_COMMIT not in version:
        raise SystemExit("Use the release specified by lean-toolchain")
    run("lake", "--version")
    if not args.skip_cache:
        run("lake", "exe", "cache", "get", *cache_modules())
    check_revisions()
    run("lake", "--wfail", "build")
    # Force a fresh traversal even when Lake has cached this compilation.
    run("lake", "env", "lean", "-DwarningAsError=true", "Axioms.lean")
    if args.replay:
        replay()
    if args.comparator:
        run("lake", "comparator", "--paranoid")


if __name__ == "__main__":
    main()
