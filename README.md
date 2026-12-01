# Global Broom Minimizers and Phase Transitions of a Weighted Tree Balance Index

**KJye Wang · Preprint — Version 0.1 · December 2, 2026**

[![Version DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24726107.svg)](https://doi.org/10.5281/zenodo.24726107)

[Zenodo archive](https://zenodo.org/records/24726107) · [Read the paper (PDF)](manuscript/manuscript.pdf) · [Theorem map](verification/theorem_mapping.md) · [Verification report](verification/verification_report.md) · [Source and literature history](verification/provenance.md)

**Supplement E01 (v1.0.0).** Prescribed-weight maxima, full-score recognition, exact search and rational certificates. [Supplement and proof map](supplements/e01-maxima/) · [Supplement PDF](supplements/e01-maxima/supplement.pdf) · [Supplement release](https://github.com/WKJye/broom-tree-extrema/releases/tag/supplement-e01-v1.0.0)

## Abstract

We determine every minimizer of the entropy-based tree balance index $J^1$ among rooted trees with prescribed positive leaf weights, zero internal weights and no unary vertices. Every minimizer is a broom. Its heaviest leaves occupy the terminal star and the remaining weights increase weakly along the binary handle. This extends the equal-weight broom theorem of Schubr and reduces global optimization to sorting and a linear scan. For a single leaf of weight $W\ge1$ and unit background weights, the optimal head shrinks monotonically. There are no switches through four leaves, only adjacent switches from five to 24 leaves, and exactly one nonadjacent switch for every larger leaf count, into the binary caterpillar. We determine the subsequential limits of the normalized first threshold and a second-order expansion for the last. A heterogeneous background permits repeated reversals before the eventual head size stabilizes.

## Main results

- **Prescribed positive weights, §§2–3.** Sort the leaf weights, place the largest $k$ in the head, and put the others on the handle in nondecreasing order from the root. Comparing $k=2,\ldots,n$ gives every global minimizer, including ties. The cost is $O(n\log n)$ under exact real comparison and unit-cost arithmetic and logarithms.
- **Equal weights, §4.** There is one minimizing unordered shape. Its head has at least $\lceil n/2\rceil$ leaves and its size never decreases when a leaf is added to the model. The paper derives these results from the weighted theorem and the fixed-head score. An earlier public preprint gives the equal-weight theorem, including uniqueness, monotonicity and the half-head bound. [Schubr, Theorem 1.1, 29 November 2026](https://research.luminaryoddities.org/brooms-uniquely-minimize-universal-tree-balance-index-equally-weighted-leaves/v/1)
- **One heavy leaf, §§5–6.** Strict one-way crossing orders every pair of candidate heads. A three-leaf head has a short winning interval for $n=24$ and never wins, even at a tie, for $n\ge25$. The normalized first threshold has cluster set $[0,1]$. For $c=\log 2$, the last threshold is $n(\log n-\log\log n-2-c+o(1))/(2c)$, and every noncaterpillar head tied there is asymptotic in size to $n/\log n$.
- **Heterogeneous backgrounds, §7.** An explicit lexicographic comparison determines the unique eventual head. For background $(2,4,20)$, the head sizes at weights $21,25,50,8000$ are respectively $2,3,2,3$.
- **Computation and formalization, §§8–9.** The public data comprise 127 full phase diagrams with 3,424 rational switching intervals through 128 leaves, plus first and last switches only at 1,000 and 10,000 leaves.

## Repository contents

| Directory | Contents |
|---|---|
| [manuscript](manuscript/) | LaTeX source, bibliography, generated vector figures and tables, and the compiled paper |
| [formalization](formalization/) | Lean 4 project, locked dependencies, mathematical modules, declaration inventory and audit drivers |
| [computation](computation/) | Sorted-weight solver, tree enumeration, interval generators, Lean/CSV comparison and plotting scripts |
| [certificates](certificates/) | Rational lower and upper bounds with the winning physical head sizes on both sides |
| [verification](verification/) | Proof-to-code registers, reproduction results, source revision and priority check |

## Build the paper

With Tectonic (tested with 0.17.0), from the repository root:

```sh
cd manuscript
tectonic main.tex
cp main.pdf manuscript.pdf
```

The checked-in figures and tables suffice for the build. Tectonic runs BibTeX and resolves cross-references. A standard TeX Live installation can also build the source with `latexmk -pdf main.tex`.

## Reproduce the calculations

Use Python 3.11 or newer with assertions enabled. The proof checks below use only the standard library. From the repository root:

```sh
python3 computation/minimum_brooms.py 2 4 20 25 --bits 40
python3 computation/verify_four.py
python3 computation/verify_broom_structure.py
python3 computation/check_jump_25.py
python3 computation/generate_certificates.py --workers 3
python3 computation/generate_endpoints.py
python3 computation/check_tables.py
python3 computation/make_phase_table.py
```

The full generator subdivides the weight axis, proves winner dominance on each interval and bounds the infinite tail. The comparison script matches the generated rational results to the public Lean data. To reproduce the plots and the four-leaf table, use a plotting environment (tested with Python 3.14) and run:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r computation/requirements-figures.txt
.venv/bin/python computation/generate_examples.py
.venv/bin/python computation/generate_phase_figures.py
```

## Verify with Lean

Install [elan](https://github.com/leanprover/elan) and make its `lake` command available. From the repository root:

```sh
cd formalization
sh verify.sh
```

The pinned toolchain is Lean 4.19.0. The script obtains the locked public dependencies, builds the large table chunks sequentially, prints selected theorem types and axiom sets, audits the local theorems and replays the logical declarations. The first run requires network access for dependencies, enough disk space for mathlib and time for the exact table proofs. See the [formal audit](verification/formal-audit.md).

## Citation and status

Wang, KJye. (2026). *Global Broom Minimizers and Phase Transitions of a Weighted Tree Balance Index* (Version 0.1) [Preprint]. Zenodo. [10.5281/zenodo.24726107](https://doi.org/10.5281/zenodo.24726107)

For a computation, also identify the revision used. [Archived source commit](https://github.com/WKJye/broom-tree-extrema/commit/3b251d8550a7cfd1e800dcc65e9a558d5d52a62d) · [GitHub release v0.1.0](https://github.com/WKJye/broom-tree-extrema/releases/tag/v0.1.0) · [Machine-readable citation](CITATION.cff)

AI assistance contributed to proof exploration, Lean and Python development, manuscript preparation and verification. Independent human mathematical review has not been recorded for this edition.

### Maintaining and citing versions

The GitHub repository is the working copy of the manuscript, proofs and programs. Zenodo preserves each stable preprint and its supporting files. Cite the version DOI for results from a particular edition. For the work across editions, use the [concept DOI 10.5281/zenodo.24726106](https://doi.org/10.5281/zenodo.24726106).

For a substantive update, identify the public Git commit, verify its files and use **New version** on the existing Zenodo record. Link the new version DOI from the matching GitHub release and record its source commit and checksums. Routine citation or metadata corrections can be made in the existing record. Keep the direct preprint deposit as the single Zenodo version series for this work. [Zenodo versioning guide](https://help.zenodo.org/docs/deposit/manage-versions/)

### Licenses

The author’s paper, figures, tables, numerical certificates and research documentation are available under CC BY 4.0. MIT covers the author’s Lean and Python code and build scripts. Third-party materials retain their original terms. [Rights notice](LICENSE)
