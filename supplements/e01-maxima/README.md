# Maximizers and exact search for a weighted tree balance index

KJye Wang · E01 supplement 1.0.0 · 2 December 2026 (Japan time)

This supplement to P01 studies global maximizers with prescribed positive leaf weights, zero internal masses and unrestricted branching without unary vertices. It includes the finite search for score one, exact optimization in a specified arithmetic model, rational certificates, and the finite counterexample with background (1,1,22). [Paper PDF](supplement.pdf) · [LaTeX source](supplement.tex) · [Supplement release](https://github.com/WKJye/broom-tree-extrema/releases/tag/supplement-e01-v1.0.0) · [Parent preprint, version 0.1](https://doi.org/10.5281/zenodo.24726107)

**Citation.** Wang, KJye. 2026. *Maximizers and exact search for a weighted tree balance index*. Supplement E01, version 1.0.0, to *Global broom minimizers and phase transitions of a weighted tree balance index*. The [versioned supplement](https://github.com/WKJye/broom-tree-extrema/releases/tag/supplement-e01-v1.0.0) identifies the additional results. The parent DOI identifies the original paper.

## Proofs and evidence

The written sources in the table are from research commit **d351da7e89af23a164b573d0624170869d1a4b00**. The English supplement contains the proofs. The formalization directory includes the modules in the table and all their project imports. Lean represents repeated weights by a multiset. Its general branch constructor has two distinguished children plus a family of additional children. In the Python witnesses, integers are one-based input labels and arrays are unordered children.

| Public result | Original written proof | Formal and executable evidence |
|---|---|---|
| Theorem 2.1. All full-score trees are exactly the successful equal-mass merges. Each leaf ratio is an integer path product. | E01/README.md, maximum section. The non-broom example (1,1,2,2) is at the end of E01/任意正叶权的全局扫帚定理.md. | [ExtensionLeafMerge.lean](formalization/ExtensionLeafMerge.lean), namespace ExtensionExtrema.LeafMerge. See full_score_iff, score_one_iff_merges, input_merges_iff, path_mass and integral_ratios. |
| Theorem 2.2. Lightest-first search, witness and node bound. | E01/README.md, rational full-score test. | [ExtensionMergeSearch.lean](formalization/ExtensionMergeSearch.lean), namespace ExtensionExtrema.MergeSearch. largest_first and recurrence justify the choices. search_correct and search_nodes_le establish the Boolean search and its node bound. search_iff_full_score relates that search to an actual tree with positive total mass, at least two codes and the decoded inventory. Rational preprocessing, labelled Python witnesses and bit costs have written proofs. [Original implementation](computation/perfect_balance.py) |
| Theorem 3.1, Corollary 3.2. The low-entropy condition includes equality. All maximizers are shortest binary codes. Every greedy tie choice succeeds. For a sufficiently dominant leaf, all winners isolate it at the root. | E01/README.md, low-entropy section. | [ExtensionHuffman.lean](formalization/ExtensionHuffman.lean), namespace ExtensionExtrema.Huffman. See score_le_entropy, improve_branch, every_maximum_is_binary, maximum_iff_minimum_binary_depth, exists_greedy, greedy_minimizes_depth and greedy_globally_maximizes. The degree-specific cutoff, dominant-leaf corollary and priority-queue cost have written arguments. |
| Proposition 3.3. Necessary ordering of neighboring subtree masses and binary caterpillar minimizers. | E01/README.md, local order. | [ExtensionExtremaExchange.lean](formalization/ExtensionExtremaExchange.lean), exchange_den, exchange_num, exchange_strict and ordered_blocks_of_min. Reversing the strict swap gives the maximizing order. [ExtensionExtrema.lean](formalization/ExtensionExtrema.lean), ExtensionExtrema.Binary.comb_of_score_min. |
| Proposition 3.4. Complete three-leaf endpoints with ties. | E01/README.md, three-leaf case. | [ExtensionExtrema.lean](formalization/ExtensionExtrema.lean), namespace ExtensionExtrema.ThreeLeaf. shallow_mono, heaviest_crossing and lightest_beats_star prove scalar comparisons after deriving the two shape formulas. |
| Theorem 4.1 and the multiplicity variant. Subset search, serial and batched parametric search, all ties, polynomial time for a fixed number of distinct weights. | E01/算法与复杂度.md §§1–2. | Written proof in §4. The unrestricted integer-residual oracle is implemented for the surrogate in [arbitrary_weights.py](computation/arbitrary_weights.py). The exact-real parametric and count-vector procedures are mathematical algorithms. |
| Theorem 5.1. Rounding errors, exact surrogate extrema, interval certificates, strict uniqueness and eventual success for a unique optimizer. | E01/算法与复杂度.md §3. | [ExtensionRatioCertificates.lean](formalization/ExtensionRatioCertificates.lean), namespace Research.RatioCertificates. See terms_leaves, numerator_error, minimum_interval, maximum_interval, score_error, grid_separation, bracket_min, bracket_max, strict_minimum, strict_maximum and eventually_strict_margin. These assume the stated coefficient accuracy or oracle property where appropriate. The Python logarithm enclosures, labelled-clade distance, DP and operation counts have written proofs. |
| Proposition 5.2. Exact ties via common-base degree products and depth-sum convolution. | E01/算法与复杂度.md §4. | [ExtensionRatioCertificates.lean](formalization/ExtensionRatioCertificates.lean), product_identity and common_base_compare. The convolution strategy, tie enumeration and complexity bounds are written results. |
| Background (1,1,22), heavy weights 24 and 25. A single weight increase grows the minimizing head from two to three. | E01/单大权极限.md, final subsection. | [Five-shape table](heterogeneous-table.tex), [rational enumerator](computation/heterogeneous_table.py) and [winning weighted trees](verification/heterogeneous.txt). All 26 labelled trees at each weight. These specific two weights have rational computational certificates. The four-leaf formal classification in the parent archive concerns the (2,4,20) background. |

Lemant et al. give the local equality condition. Manojlović et al. prove the binary restriction of the Huffman result in Proposition 2. Goulden et al. describe the same arity multiplication in splitting trees. This supplement uses these antecedents and classical fractional programming. The targeted check on 2 December 2026 (Japan time) revisited the arXiv version history, the original authors' text and Schubr's research listing. Schubr's 29 November preprint proves the equal-weight minimum theorem. [Manojlović et al.](https://arxiv.org/html/2507.08615v1#S2.SS4) · [Schubr](https://research.luminaryoddities.org/brooms-uniquely-minimize-universal-tree-balance-index-equally-weighted-leaves/v/1) · [Goulden et al.](https://arxiv.org/abs/1711.04109v3)

P02 also contains the complete rational subset solver and uses the path-product identity for a constrained problem. Its reductions concern positive internal masses or topology constraints. This supplement gives the free leaf-only search. [P02 archived report](https://doi.org/10.5281/zenodo.24726789) · [Shared original rational program](https://github.com/WKJye/tree-balance-optimization/blob/d22011eedb3e0245d9ddc0c4d4e8fec31e04b68b/computation/E01/arbitrary_weights.py)

## Reproduction

From this supplement directory, run the following with Python 3.11 or newer and assertions enabled.

~~~sh
python3 computation/perfect_balance.py 1 1 1 3
python3 computation/arbitrary_weights.py --bits 40 2 4 20 25
python3 computation/check_supplement.py
python3 computation/heterogeneous_table.py
tectonic supplement.tex
~~~

The cross-check enumerates all 121 weight multisets with two through five leaves and integer weights from 1 to 4. It tests for a full-score tree by independent enumeration and checks every returned witness. Thirty inputs admit such a tree. Separate cases exercise rational rescaling and an infeasible input with integral reciprocal weights. For three four-leaf inputs, all 26 scores receive independent rational enclosures and are compared with the two extrema certified at 40 bits. All five positive strict uniqueness certificates are supported by separate enumeration. On (1,2,3,1000), the entropy inequality and equality between the maximizing trees and the binary minimum-depth trees are checked explicitly. [Actual output](verification/computation.txt)

The independent score routine in verify_four.py uses the rational atanh series with an explicit geometric remainder. These three original files, perfect_balance.py, arbitrary_weights.py and verify_four.py, reproduce the research commit byte for byte. The heterogeneous table generator computes the entries directly from the enumerated scores. The distributed PDF was typeset with Tectonic and checked for unresolved references, glyph errors and overflowing boxes.

With Elan and network access to obtain the pinned Lean/mathlib dependencies, run the following.

~~~sh
sh formalization/verify.sh
~~~

The local replay built all 17 project modules in this supplement and audited 932 Lean theorem declarations, including auxiliary and generated declarations. The audit rejects project axioms and theorem dependencies outside propext, Classical.choice and Quot.sound. The mathematical modules are the exact files from the research commit. Mathlib and external packages are obtained from the lock. The Python implementations and complete runtime analysis have written proofs and the stated finite checks. [Build and audit driver](formalization/verify.sh) · [Module checksums](formalization/sources.tsv) · [Audit output](verification/lean-audit.txt)

The private source commit identifies research provenance. The supplement Release records its public timestamp. AI systems assisted in proof exploration, implementation, formalization, English preparation and checking. Independent specialist review has not been recorded. KJye Wang's paper and research documentation use CC BY 4.0, original code uses MIT, and third-party materials retain their own terms. [Rights notice](LICENSE)
