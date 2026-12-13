#!/usr/bin/env python3
"""Local consistency checks for this project's sources and registration files."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import tomllib

import yaml

from verify import THEOREMS, AXIOMS

ROOT = Path(__file__).resolve().parents[1]
PROJECT = "PierceQuarter"
PUBLIC = THEOREMS[4:]
SCHEMA_SHA = "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"
LICENSE_SHA = "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"
MANIFEST_SHA = "0f1d84468ea911a6e6876409bea9d653b1f8f1814889c8055c60956a37b496b4"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(name):
    path = ROOT / name
    require(path.is_file() and not path.is_symlink(), f"Missing or linked file {name}")
    return path.read_text(encoding="utf-8")


def unique(pairs):
    mapping = {}
    for key, value in pairs:
        require(key not in mapping and key != "<<", f"Duplicate or merged key {key}")
        mapping[key] = value
    return mapping


class UniqueLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        return unique(self.construct_pairs(node, deep=deep))


def project():
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.35.0",
            "Unexpected toolchain")
    require(sha256((ROOT / "LICENSE").read_bytes()).hexdigest() == LICENSE_SHA,
            "Expected the complete Apache 2.0 text")
    require(sha256((ROOT / "lake-manifest.json").read_bytes()).hexdigest() == MANIFEST_SHA,
            "The pinned Lake manifest has changed")
    lake = tomllib.loads(read("lakefile.toml"))
    require(lake["defaultTargets"] == [PROJECT, "Solution", "Axioms"],
            "Unexpected build targets")
    require(lake["leanOptions"] == {"autoImplicit": False, "warningAsError": True},
            "Unexpected proof compiler options")
    manifest = json.loads(read("lake-manifest.json"), object_pairs_hook=unique)
    deps = manifest["packages"]
    direct = [pkg["name"] for pkg in deps if not pkg["inherited"]]
    require(lake["name"] == manifest["name"] and
            [p["name"] for p in lake["require"]] == direct == ["mathlib"],
            "Check project name and direct dependencies")
    for pkg in deps:
        require(pkg["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", pkg["rev"]) and
                re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", pkg["url"]),
                f"Unexpected dependency {pkg['name']}")
    print(f"Checked toolchain, licence, Lake project and {len(deps)} Git pins.")


def sources():
    modules = {}
    imports = {}
    for path in sorted([*ROOT.glob("*.lean"), *(ROOT / PROJECT).rglob("*.lean")]):
        rel = path.relative_to(ROOT)
        name = ".".join(rel.with_suffix("").parts)
        s = read(rel)
        modules[name] = s
        require(re.match(r"\A/-.*?-/\s*module\s*\n", s, re.S),
                f"Missing module header in {name}")
        require(len(s.splitlines()) <= 10000, f"Oversize source {name}")
        imports[name] = re.findall(r"^(?:public )?import ([\w.]+)$", s, re.M)
        if name != "Challenge":
            require(not re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe)\b|"
                                  r"^(?:public |private )?axiom\s", s, re.M),
                    f"Review prohibited proof construct in {name}")
    require(imports["Challenge"] == ["Mathlib.Analysis.SpecialFunctions.Pow.Real"],
            "Review Challenge imports")
    seen = set()

    def visit(name):
        require(name in modules, f"Missing local module {name}")
        if name in seen:
            return
        seen.add(name)
        for dep in imports[name]:
            if not dep.startswith(("Mathlib.", "Lean.")):
                visit(dep)

    visit("Solution")
    require(seen == {"Solution"} | {n for n in modules if n.split(".")[0] == PROJECT},
            "The Solution import graph includes the wrong local files")
    visit("Axioms")
    require(seen == modules.keys() - {"Challenge"}, "Check the axiom audit imports")
    print(f"Checked {len(modules)} Lean modules and separation of the two import graphs.")
    return modules


def comparison(modules):
    expected = dict(challenge_module="Challenge", solution_module="Solution",
                    theorem_names=list(PUBLIC), definition_names=[],
                    permitted_axioms=list(AXIOMS))
    config = json.loads(read("comparator.json"), object_pairs_hook=unique)
    require(config == expected, "Unexpected Comparator selection")
    ch, sol = modules["Challenge"], modules["Solution"]
    require(len(ch.encode()) <= 32*1024 and len(ch.splitlines()) <= 300,
            "Challenge exceeds the advisory size threshold")
    require(ch.count("  sorry\n") == len(PUBLIC), "Check deliberate Challenge holes")
    run = r"^def Run [\s\S]*?\n\n"
    require(re.findall(run, ch, re.M) == re.findall(run, sol, re.M) and
            len(re.findall(run, ch, re.M)) == 1, "Mismatched Run definition")
    require(set(re.findall(r"^theorem (\w+)", ch, re.M)) ==
            {n.split(".")[-1] for n in PUBLIC}, "Unexpected Challenge declarations")
    # Match the full prefix up to the proof marker. Local let bindings also contain :=.
    for decl in PUBLIC:
        name = decl.split(".")[-1]
        pattern = rf"^(theorem {name}\b[\s\S]*?) := by\n  sorry\n"
        headers = re.findall(pattern, ch, re.M)
        require(len(headers) == 1 and sol.count("\n" + headers[0] + " := ") == 1,
                f"Different theorem headers for {name}")
    require(set(re.findall(r"^#print axioms ([.\w]+)$", modules["Axioms"], re.M))
            == set(THEOREMS), "Incomplete axiom checks")
    print(f"Checked the Run definition and all {len(PUBLIC)} theorem headers as text.")


def paper():
    source = read("paper/paper.tex")
    body = source.split(r"\begin{abstract}", 1)[1].split(r"\end{abstract}", 1)[0]
    text = body.strip().replace(r"\[", "$$").replace(r"\]", "$$").replace("Lean~4", "Lean 4")
    require(text == read("SUBMISSION.md").split("```tex\n", 1)[1].split("\n```", 1)[0],
            "The deposit abstract differs from the manuscript")
    for name in PUBLIC:
        require(r"\lean{" + name.split(".")[-1] + "}" in source,
                f"Missing statement reference in the paper for {name}")
    print("Matched the deposit abstract and the six theorem names in the paper.")


def metadata(schema):
    raw = read("formalization.yaml")
    require(len(raw.encode()) <= 256*1024, "Oversize metadata")
    data = yaml.load(raw, Loader=UniqueLoader)
    p = data["project"]
    require(data["version"] == "v0.4" and p["license"] == "Apache-2.0" and
            p["authors"] == p["responsible_maintainers"] == ["Jason Davies"] and
            0 < len(p["description"]) <= 10000 and 0 < len(p["name"]) <= 300,
            "Unexpected project metadata")
    require(data["classification"] == {"arxiv": ["math.NT"], "msc2020": ["11A67", "11Y16"]},
            "Check subject classifications")
    require(any(s["type"] == "original-proof" and s["relationship"] == "other"
                for s in data["sources"]) and
            all(s["relationship"] in {"background", "other"} for s in data["sources"]),
            "Review source relationships")
    require(data["review"]["status"] and data["automation"]["methods"],
            "Missing disclosures")
    status = data["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0 and
            tuple(status["axioms"]) == AXIOMS, "Unexpected proof status")
    for entries in [status["main_results"], data["alignment"]]:
        require(tuple(e["declaration"] for e in entries) == PUBLIC,
                "Metadata and Comparator targets differ")
    for i, item in enumerate(status["main_results"]):
        axioms = [AXIOMS[0], AXIOMS[2]] if i < 2 else list(AXIOMS)
        require(item["file"] == "Solution.lean" and item["sorry_count"] == 0 and
                item["comparator_config"] == "comparator.json" and item["axioms"] == axioms
                and not item["literature_dependencies"], "Unexpected theorem metadata")
    print("Checked local metadata consistency.")
    if schema is not None:
        from jsonschema import Draft7Validator
        contents = schema.read_bytes()
        require(sha256(contents).hexdigest() == SCHEMA_SHA, "Unexpected schema digest")
        spec = json.loads(contents)
        Draft7Validator.check_schema(spec)
        Draft7Validator(spec).validate(data)
        print("Validated formalization.yaml against the pinned upstream v0.4 schema.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path, help="path to the v0.4 JSON Schema")
    args = parser.parse_args()
    project()
    comparison(sources())
    paper()
    metadata(args.schema)


if __name__ == "__main__":
    main()
