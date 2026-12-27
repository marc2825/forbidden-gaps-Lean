# Forbidden gaps in words under adjacent transpositions

[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-3865a3)](lean-toolchain)
[![Mathlib v4.24.0](https://img.shields.io/badge/Mathlib-v4.24.0-397a72)](lake-manifest.json)
[![Code: MIT](https://img.shields.io/badge/Code-MIT-22865a)](LICENSE)
[![Papers: CC BY 4.0](https://img.shields.io/badge/Papers-CC%20BY%204.0-75549c)](papers/LICENSE.md)

Lean 4 formalizations for two preprints by Masahiro Kono. Version 0.19.0 combines their proofs in one Lake project.

[yukicoder No. 3587 — Too Good to Swap](https://yukicoder.me/problems/no/3587) inspired this work and corresponds to the case $K = \{2\}$ in Paper I.

| Preprint on Zenodo | Files | Theorem map | Standalone project |
|---|---|---|---|
| I. [Connectivity of words with forbidden gaps under adjacent transpositions](https://zenodo.org/records/25673533)<br>[![Paper I DOI: 10.5281/zenodo.25673533](https://zenodo.org/badge/DOI/10.5281/zenodo.25673533.svg)](https://doi.org/10.5281/zenodo.25673533) | [PDF](papers/connectivity/paper.pdf) · [TeX](papers/connectivity/main.tex) · [BibTeX](papers/connectivity/references.bib) | [25 numbered results](PAPER_I.md) (Extended column) | 0.19.0 |
| II. [Distances between words with forbidden gaps under adjacent transpositions](https://zenodo.org/records/25673927)<br>[![Paper II DOI: 10.5281/zenodo.25673927](https://zenodo.org/badge/DOI/10.5281/zenodo.25673927.svg)](https://doi.org/10.5281/zenodo.25673927) | [PDF](papers/distances/paper.pdf) · [TeX](papers/distances/main.tex) · [BibTeX](papers/distances/references.bib) | [27 numbered results and Remark 5.2](PAPER_II.md) | 0.18.0 |

The two projects share proofs. The [declaration index](DECLARATIONS.md) lists 2,656 named theorems and lemmas in 405 modules, including auxiliary results. The maps above identify the exact TeX sources and any differences in proof strategy. See the [construction notes](THEOREMS.md) for details. The finite experiments are packaged separately with each paper.

## Build a paper

Both preprints are version 1.0.0 (December 2026). In either `papers/connectivity/` or `papers/distances/`, run the following commands. The output is `main.pdf`. The supplied `paper.pdf` stays unchanged.

```sh
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## Check the Lean proofs

Run the following commands from the repository root.

The files `lean-toolchain` and `lake-manifest.json` pin Lean 4.24.0 and Mathlib v4.24.0 (commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`). Install Git, elan and Python 3.10 or later. Start in this directory with network access for the pinned packages and the Mathlib cache. Leave the manifest unchanged.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
python3 -B verify.py --serial --batch-audit --isolate-from RealGapSeries --log local.txt
lake build
lake env lean -j1 -DElab.async=false StatementsI.lean
lake env lean -j1 -DElab.async=false Statements.lean
python3 -c "from pathlib import Path as P; assert P('local.txt').read_text(encoding='utf8').splitlines() == P('AXIOMS.txt').read_text(encoding='utf8').splitlines()"
```

The serial command builds the modules in import order before running `lake build`. On machines with more memory, `python3 -B verify.py --log local.txt` runs the complete audit in one Lean process after the build. Serial execution limits concurrency. It cannot cap the memory needed for a single import, especially in complex analysis. The `StatementsI.lean` file prints selected formal types. It is separate from the proof modules and the audit. Build products and downloaded dependencies are excluded.

## What the checks establish

Each declaration in `Audit.lean` has a `#print axioms` command. The verifier compares the imported modules and the names in the audit with the source tree. It rejects placeholders, user axioms, `native_decide` and unexpected transitive dependencies. The allowed Lean foundations are `propext`, `Classical.choice` and `Quot.sound`. See [AXIOMS.txt](AXIOMS.txt) for the individual results.

Version 0.19.0 adds 53 declarations in 13 modules. The new results include the actual set of each component, a literal terminal skeleton, the extended Proposition 1.5 including the real exponential estimate, a supremum attained in the limit, and the density criterion in real limits. The worked example separately evaluates 15 coefficients using kernel computation.

The combined project has not been rebuilt in full from a clean checkout. The release check built 166 modules and audited 1,427 declarations, including all additions. The 88 declarations of the 14 analytic modules for Corollary 1.3(b) use the matching audit of version 0.13.0. The local sources of these modules and their project dependencies are unchanged. Another 1,141 declarations belong only to the Paper II project and use the matching version 0.18.0 audit. The commands above let a reader rerun the entire project from source. Coverage is assessed at the level of theorem statements. Alternative proofs, the open question, running-time analysis, manuscript prose and empirical results are distinguished in the map.

## Attribution

See [CITATION.cff](CITATION.cff) for citation data. OpenAI Codex and Anthropic Claude assisted with the formalization.

## Reuse

The original software and its documentation are available under the [MIT License](LICENSE). Dependencies retain their own licenses.

The preprints and their LaTeX sources in [papers/](papers/) are licensed separately under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [paper license notice](papers/LICENSE.md) for attribution and scope.
