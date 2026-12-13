#!/usr/bin/env python3
"""Check that the axiom audit and two deliberate changes to the claimed estimates.

Run after building the Lean project. All modifications are to disposable test inputs.
The expected failures are diagnostic checks, never proof dependencies.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def check_challenge(root, base, env):
    # Leave the entire project's build directory off the Lean search path.
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT,
                                          env=env, text=True).strip()).resolve()
    packages = (ROOT / ".lake/packages").resolve()
    deps = []
    for item in base.split(os.pathsep):
        path = (ROOT / item).resolve()
        if path.is_relative_to(packages) or path.is_relative_to(prefix):
            deps.append(str(path))
    shutil.copyfile(ROOT / "Challenge.lean", root / "Challenge.lean")
    result = subprocess.run(["lean", "Challenge.lean"], cwd=root,
                            env={**env, "LEAN_PATH": os.pathsep.join(deps)},
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (result.returncode != 0 or result.stdout.count("warning:") != 6 or
            result.stdout.count("declaration uses `sorry`") != 6):
        raise SystemExit("Unexpected independent Challenge compilation.\n" + result.stdout)
    print("Challenge compiled against dependencies alone with the six expected holes.",
          flush=True)


def main():
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    env.setdefault("LEAN_NUM_THREADS", "4")
    base = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=ROOT, env=env, text=True).strip()
    scratch = ROOT / "build"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        root = Path(tmp)
        check_challenge(root, base, env)
        env["LEAN_PATH"] = tmp + os.pathsep + base

        def check(expected, *args):
            result = subprocess.run(["lean", "-DwarningAsError=true", "-R", tmp, *args],
                                    cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            if expected:
                if result.returncode == 0 or not all(s in result.stdout for s in expected):
                    raise SystemExit("Unexpected negative test result.\n" + result.stdout)
            elif result.returncode != 0:
                raise SystemExit("Could not prepare the control.\n" + result.stdout)

        # Put an unused assumption in an additional implementation module.
        # Copy local artifacts to leave the working tree untouched.
        directory = root / "PierceQuarter"
        lib = ROOT / ".lake/build/lib/lean"
        shutil.copytree(lib / "PierceQuarter", directory)
        for obj in lib.glob("PierceQuarter.*"):
            shutil.copyfile(obj, root / obj.name)
        inject = directory / "Control.lean"
        name = "PierceQuarter.onlyForNegativeControl"
        inject.write_text("module\npublic import Init\npublic axiom " + name + " : True\n",
                          encoding="utf-8")
        check(None, "-o", directory / "Control.olean", inject)
        audit = (ROOT / "Axioms.lean").read_text(encoding="utf-8")
        neg = root / "GuardControl.lean"
        neg.write_text(audit.replace("import Lean.Util.CollectAxioms",
                                     "public import PierceQuarter.Control\n"
                                     "import Lean.Util.CollectAxioms"), encoding="utf-8")
        check([f"Disallowed axioms in {name}"], neg)
        print("The traversal rejected an unused additional axiom.", flush=True)

        # The same proof must fail for a smaller leading coefficient.
        solution = (ROOT / "Solution.lean").read_text(encoding="utf-8")
        variant = root / "Coefficient.lean"
        variant.write_text(solution.replace("2 * Real.log 2", "3 * Real.log 2"),
                           encoding="utf-8")
        check(["Type mismatch", "2 * Real.log 2", "3 * Real.log 2"], variant)
        print("The proof rejected the change from 1/(2 log 2) to 1/(3 log 2).", flush=True)

        # Counting the upper endpoint is a different local assertion.
        endpoint = root / "Endpoint.lean"
        original = "(x i : ℝ) < 2 * A"
        altered = "(x i : ℝ) ≤ 2 * A"
        prelude, claims = solution.split("theorem dyadic :", maxsplit=1)
        source = prelude + "theorem dyadic :" + claims.replace(original, altered, 1)
        endpoint.write_text(source, encoding="utf-8")
        check(["rewrite", "2 * A"], endpoint)
        print("The proof rejected a closed upper endpoint in the dyadic theorem.", flush=True)


if __name__ == "__main__":
    main()
