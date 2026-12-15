# Submission notes for Jason Davies

**Private preparation, 13 December 2026.** No deposit, public repository, registration or identifier for this work is asserted. The local build and packaging commands do not submit anything.

## Shared publication details

| Field | Value |
| --- | --- |
| Title | A quarter-power bound for finite Pierce expansions |
| Author and contact | Jason Davies · [jason@jasondavies.com](mailto:jason@jasondavies.com) |
| Subject | [math.NT, Number Theory](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/taxonomies/arxiv-categories.json) |
| [MSC 2020](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/taxonomies/msc2020-codes.json) | Primary 11A67, secondary 11Y16 |
| Keywords | Pierce expansions, iterated remainders, determinant method, formal verification |
| Manuscript | [PDF](paper/paper.pdf) and [single-file source](paper/paper.tex) |
| Planned repository | [jasondavies/pierce-quarter-power](https://github.com/jasondavies/pierce-quarter-power) |
| Formalisation | Lean 4.37.0 and Mathlib, with [six compared statements](Challenge.lean) |

The [previous Hexagon paper](https://hexagonmath.org/2610.00588v1) links to [ORCID 0009-0009-2264-445X](https://orcid.org/0009-0009-2264-445X). Confirm the contributor account at deposit. The Palomar metadata uses the author's name as a string and omits optional ORCID information.

## Abstract for a TeX field

```tex
For integers $0<b<a$, let $P(a,b)$ be the number of steps taken by
$x\mapsto a\bmod x$ to reach zero from $b$. We prove, uniformly in $b$,
$$
 P(a,b)\le a^{1/4}\exp\!\left(\frac{L^2}{2\log 2}+O(L\log L)\right),
 \qquad L=\log\log a.
$$
For $s$ in a compact subinterval of $(0,1)$ we obtain a corresponding
bound for the visits to $[a^s,2a^s)$, with $1/4$ replaced by $s(1-s)$
and $\log 2$ by $\log(1/s)$. We evaluate monomials in the remainders
and quotients along consecutive segments of the orbit. An induction
on the segment length controls linear combinations of the rows.
Multiplication by a polynomial in the first remainder then separates
groups of rows at a small cost in rank. The bounds are formalised
in Lean 4.
```

## Provenance text for review

Jason Davies initiated and directed this investigation. GPT-6.3-Astra (OpenAI) developed the quarter-power argument and its Lean 4 formalisation, drafted and revised the manuscript, and performed mathematical and bibliographic checks. The formalisation reuses elementary definitions and lemmas for the iteration from the author's earlier work. The accompanying paper and Lean project give the same quantitative bounds. The proof uses the standard axioms of Lean and no additional number-theoretic hypothesis. The mathematical audit and mechanical checks are distinct from independent human peer review.

The text was primarily AI-generated. The author should describe his own understanding, participation and review as they stand at submission. The earlier paper's declarations of personal understanding and model use do not determine the answers for this paper.

## Local handoff

From the project root, use `make package` to generate the following files. See [VERIFICATION.md](VERIFICATION.md) for the full test and environment details.

| File | Use |
| --- | --- |
| `dist/pierce-quarter-power-tex.zip` | Hexagon upload, containing only `paper.tex` at the archive root |
| `dist/pierce-quarter-power.zip` | Full portable review copy, including the Lean project, manuscript, audits and scripts |
| `dist/SHA256SUMS` | Digests of both archives, the manuscript PDF and TeX source, relative to the project root |

Check `git status --short` and `git rev-parse --verify HEAD` in the new repository before recording a revision. The latter prints the full SHA without embedding a self-referential hash inside the commit. Rebuild and recheck after changes. The full ZIP can be reproduced after extraction without any Git history.

### Moving the commit offline

In the Git repository, `make git-bundle` creates `dist/pierce-quarter-power.bundle`, `dist/REVISION` and `dist/BUNDLE.sha256`. This optional bundle preserves the committed revision for registration. The ZIPs omit Git history. Run `sha256sum -c dist/BUNDLE.sha256` from the project root to check the bundle. To copy the committed project to a new location without a public remote, use `git clone -b main /path/to/pierce-quarter-power.bundle pierce-quarter-power` and compare `git rev-parse HEAD` with the recorded revision.

## Independent Palomar record

Use the [official instructions](https://palomar-registry.org/how-to-submit) and [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) at the time of submission. The [toolchain floor](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/toolchains.json) and [rendering support](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/verso-toolchains.json) can change.

* This is an ordinary, substantive formalisation at the repository root. The package is ready for a **new entry**. Leave the previous-record identifier empty. The entry [PALOMAR-2026-10-27-000017 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-27-000017&version=1) belongs to the earlier result and appears as related work only.
* After author approval, Palomar will need the **public GitHub repository** for this work and the **full 40-character SHA** of the chosen public commit. The default path fields may be left blank. The files are [formalization.yaml](formalization.yaml), [comparator.json](comparator.json), [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) at the root.
* The project is recorded as an original result presented here together with its manuscript. If another source presents the result before registration, review the source relationships against the then-current policy. A new public source may change the appropriate origin classification.
* Review the [Apache 2.0 licence](LICENSE) for the entire submitted snapshot, including the paper, before making the repository public. The record names Jason Davies as author and responsible maintainer. Confirm the maintainer and automation disclosures and update any review information supported by subsequent checks.
* An authorised submitter must establish push access and declare the submission relationship. The remote checks create public workflow records. Retain the private status link. Registration is a further decision after the registry's checks and review.

## New Hexagon work

[Hexagon’s deposit guidance](https://hexagonmath.org/about) calls for pdfLaTeX sources and excludes formalisation code. Upload **only `dist/pierce-quarter-power-tex.zip`** as the manuscript source. The bibliography is included. The TeX file has no local package, data, image or shell-escape dependency. A separate formalisation link can point to the new Palomar entry once it exists. Before deposit, check that the GitHub link in the paper opens the public repository and that the published revision matches the submission.

Use the contributor's ORCID-linked account, confirm authorship, correctness and prior-work disclosures, and select the paper distribution licence at deposit. The earlier paper used CC BY 4.0. No Hexagon licence is selected here. Check the rendered preview, especially the denominators $2\log 2$ and $2\log(1/s)$, the half-open interval, author details and links. Final deposit and all venue attestations remain with the contributor.
