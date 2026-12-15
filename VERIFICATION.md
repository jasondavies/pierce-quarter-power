# Reproducing and reviewing the proofs

The [public specification](Challenge.lean) is small enough to check directly. In particular, inspect the definition of `Run`, the position of the constants relative to the universal quantifiers, both denominators in the exponents, and the strict upper endpoint of the visit interval. [Solution.lean](Solution.lean) proves the six declarations. [AUDIT.md](AUDIT.md) describes the differences between the proofs in Lean and on paper.

## Minimal proof build

Use a Linux system with Git, [Elan](https://github.com/leanprover/elan), the build tools for Lean and Python 3.11 or later. The pinned release is `leanprover/lean4:v4.37.0`, compiler revision `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The manifest pins the sole direct library dependency, Mathlib, to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and eight transitive dependencies to their own Git revisions. No second project, local path dependency, checked-in object file or Mathlib fork is needed.

From the repository root or an extracted full archive run

```sh
python3 scripts/verify.py
```

This command uses only Python's standard library. Elan and Lake may need network access for their toolchain, dependency sources and Mathlib cache. The script asks for cache entries for the 18 directly imported Mathlib modules and their dependencies. It checks the compiler revision and the actual Git revisions and working trees of the nine packages. It removes inherited Lean search paths and runs the following two proof checks.

```sh
lake --wfail build
lake env lean -DwarningAsError=true Axioms.lean
```

Use `--skip-cache` once the dependency checkouts and library files are ready. No update of `lake-manifest.json` is needed. The script defaults to four Lean threads unless `LEAN_NUM_THREADS` is set. A new build creates files below `.lake/`. Test in a fresh directory if the provenance of existing build products is uncertain.

## Specification, assumptions and controls

The default build checks the implementation, solution and [axiom guard](Axioms.lean). The deliberate six `sorry` declarations occur only in the separate Comparator challenge. `Run` is given in full there and in the solution. No value is left for the solution to choose. The solution has no import path to the challenge. Only the challenge permits these warnings.

The guarded axiom queries cover four canonical estimates and six directly stated results.

| Declarations in `PierceQuarter` | Axioms reported |
| --- | --- |
| `exists_run`, `unique_run`, `quarter_power`, `dyadic`, `uniform`, `local_bound` | `propext`, `Classical.choice`, `Quot.sound` |
| `P_sharp`, `visits_sharp`, `P_le_quarter`, `visits_le` | `propext`, `Classical.choice`, `Quot.sound` |

From Lean 4.37.0 the core definition of `WellFounded.fixF` uses `Classical.choice`. The equations for `P`, which is defined by well-founded recursion, and lemmas such as `Nat.div_le_self` therefore report it. The definitions `Run`, `step`, `orb` and `P` themselves use no axioms.

The separate traversal checks the dependencies of every declaration imported from the proof and solution modules, including auxiliaries. It covers 536 implementation declarations and 11 solution declarations in this build. These counts include generated declarations. No additional axioms were reported.

After building, run `python3 scripts/controls.py`. In a temporary directory it compiles the Challenge with the local project's object files removed from the search path. It expects precisely six proof-hole warnings. It also verifies three failures.

* An extra unused axiom injected into an implementation module must trigger the traversal.
* Replacing $1/(2\log 2)$ by $1/(3\log 2)$ in the global conclusion must make the supplied proof fail.
* Changing the local upper endpoint to $x\le 2A$ must invalidate the rewrite from the canonical count.

The last two controls establish that these mutations are detected. They make no mathematical assertion about whether altered bounds could have different proofs.

## Comparator and replay

```sh
python3 scripts/verify.py --skip-cache --comparator
python3 scripts/verify.py --skip-cache --replay
```

The first command runs `lake comparator --paranoid` with [comparator.json](comparator.json). Use an environment that supports Lake's sandbox, including Bubblewrap and user namespaces on Linux. An outer container may prohibit the sandbox's private loopback setup. No sandbox-disabling option is required for this project. Comparator checks the six declarations against the independent specification and enforces the allowed axioms. The file lists no unspecified definitions.

The second command uses the release's `leanexport` on `Solution`, the kernel primitives and all ten named theorems. It checks the exported declarations, including `Run`, `P`, `orb`, `step` and `visits`, and requires the exact axiom set. It then invokes the six checkers on the same temporary export. These are six commands, with two modes of Lean's own checker. Replay can take considerably longer than elaboration. The export is removed when the script exits.

## Local verification record

The [transcript](verification.txt) includes source digests and the local checks for this snapshot. The fresh build started from pinned Git dependency sources without any compiled project or library files. The cache program restored 2,534 files from an existing download cache. This tested cache extraction and recompilation of this project. It did not test an empty network cache or require building Mathlib itself from source.

**Passed on 13 December 2026.** Sandboxed Comparator matched all six theorem declarations. The separate replay was accepted by `leanchecker`, `leanchecker-paranoid`, `nanoda_bin`, `con-ron`, `con-leche` and `lean4lean`.

The export for the ten theorem roots contained 25,400 theorem records, 7,818 definitions and three axiom records. Including the other record kinds, the checkers count 34,050 declarations including axioms or 34,047 excluding axioms. The file occupied 213,834,575 bytes.

The export order and byte count can vary between runs. Proof replay concerns the dependency closure of the selected declarations. The traversal above also covers project declarations outside that closure. These checks establish results about the formal statements under the specified axioms and tooling. Their interpretation, correspondence to the mathematical problem and the separate written argument remain matters for review. The local checks do not replace the registry's own protected build and editorial process.

## Metadata and finite checks

Use GNU Make and PyYAML 6 for `make audit`. [check_sources.py](scripts/check_sources.py) checks the local module graph, header and size conventions, pins, types as written in both files, the upload abstract and the registry metadata. Its text comparisons are a consistency check. Comparator performs the semantic comparison. [check_math.py](scripts/check_math.py) uses integers and exact rational arithmetic for orbit examples, ordered expansions, annulus choices and projected minors. These finite tests do not establish an asymptotic estimate.

To validate against the [upstream v0.4 schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json), also install Python's `jsonschema` package. The command below reads only a public schema. It does not transmit the metadata. The validation script checks the digest of the schema before use.

```sh
mkdir -p build
curl --fail --location --output build/v0.4.schema.json https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json
make metadata SCHEMA=build/v0.4.schema.json
```

## Paper and distribution files

Building the manuscript alone requires pdfLaTeX with the packages in the [preamble](paper/paper.tex). The checked build also needs Poppler's `pdfinfo`, `pdffonts` and `pdftotext`. It disables shell escape, uses a fixed source date and repeats compilation until the references stabilise. It checks the TeX log, labels, citations, PDF metadata, embedded fonts and external link targets. The release build uses pdfTeX 1.40.25 from TeX Live 2023 on Debian. Other tool or font versions may give different PDF bytes or pagination.

```sh
make package
make check-package
sha256sum -c dist/SHA256SUMS
```

The ZIPs have fixed timestamps and sorted entries. The complete snapshot contains the tracked sources, generated paper PDF and review material. It excludes `.git`, `.lake`, `build` and `dist`. The upload ZIP contains only `paper.tex`. The build tests that this single entry regenerates the local PDF byte for byte in the same environment. Run `make verify` for the combined local build, packaging, checker replays, Comparator and controls. Set `VERIFY_FLAGS=--skip-cache` on a prepared checkout. Schema validation is the separate optional target above.
