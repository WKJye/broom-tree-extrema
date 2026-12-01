# Provenance for version 0.1

The source is the private research repository `WKJye/broom-tree-proofs`. Its default branch was `main`. The GitHub commit API and the local Git object agreed on **d351da7e89af23a164b573d0624170869d1a4b00** on 2026-12-02. The private commit records a committer timestamp of 2026-11-27 16:09:53 +09:00. The mathematical files in this release were selected from an archive of that object. The working checkout also contained later uncommitted changes. Those changes are outside the source snapshot used here.

## Selection and editorial decisions

The manuscript draws on proofs 01, 02 and 05–11, their finite-phase appendix, and E01's prescribed-weight, algorithmic and growing-weight materials. The source reading guides, priority review, proof register and verification reports were used to locate claims. The public theorem mapping refers back to their original path names. Readers can follow the full English proofs and build the selected Lean modules using only this public repository.

The general two-level inequality replaces the need to reprove broom topology separately in the equal-weight and single-heavy sections. Both older independent formal proofs and the formal bridges to the original index remain available. The heterogeneous limit proof begins directly with sorted brooms, which the general theorem permits. The explicit finite sufficient bound for the last transition is deduced from the scalar caterpillar comparison. The score formulas, zero-weight restrictions on internal vertices, treatment of tied heads and limiting constants have been retained. The paper concentrates on minimization. The supporting E01 Huffman module is included in the audit as requested. No maximization theorem is claimed as a contribution of the manuscript.

The local mathematical Lean modules preserve the original declarations. A new Lake entry point restricts imports to the selected dependency closure. The English CSVs carry the exact original rational endpoints and are independently regenerable. Numerical displays, table entries and plots are computed from either these certificates or the original score recurrence. Supporting Python programs are drawn from E01 and the phase-certificate directory, with release-specific drivers for generation and cross-checking.

## Public records checked on 2026-12-02

| Record | Relation to the manuscript |
|---|---|
| [Lemant, Le Sueur, Manojlović and Noble, Systematic Biology 71 (2022), 1210–1224](https://doi.org/10.1093/sysbio/syac027) | Introduced the index and the leafy-tree entropy identity. Their illustrated comparisons include six leaves. See the [published figure correction](https://doi.org/10.1093/sysbio/syac060). |
| [Manojlović, doctoral thesis, City, University of London (2023)](https://openaccess.city.ac.uk/id/eprint/33094/1/Manojlovic%20thesis%202023%20PDF-A.pdf) | Chapter 2, Conjecture 2.3.2 gives the broom question in the equal-leaf context. Proposition 2.3.5, equation (2.35), computes a specified broom score with unit handle leaves and arbitrary head leaves. Proposition 2.3.6 compares the equal-weight caterpillar. |
| [Manojlović, Ahmed, Viossat and Noble, arXiv:2507.08615](https://arxiv.org/abs/2507.08615) | The arXiv version history listed v1 (2025-07-11). The [full text](https://arxiv.org/html/2507.08615v1) contains Proposition 4, Conjecture 5 and the enumeration through twelve leaves. Proposition 6 gives the equal-weight broom asymptotics at common head weight one. Sections 2.7–2.8 vary a common weight of all head leaves. The authors’ [publication list](https://robjohnnoble.github.io/publications/) also links to the preprint. |
| [Scott Schubr, Luminary Research Archive, edition 1 (2026-11-29)](https://research.luminaryoddities.org/brooms-uniquely-minimize-universal-tree-balance-index-equally-weighted-leaves/v/1) | **A public record absent from the source repository's earlier check.** The [six-page paper](https://research.luminaryoddities.org/brooms-uniquely-minimize-universal-tree-balance-index-equally-weighted-leaves/v/1/files/Broom_Tree_Conjecture.pdf), Theorem 1.1 and §§3–4, proves the all-count equal-weight broom classification, uniqueness, monotonicity in the leaf count, the half-head bound and its equality cases. It also gives further equal-weight convex-hull and asymptotic results. Its leaf weights are equal throughout. The overlap is credited in the manuscript. |
| [D. A. Huffman, Proceedings of the IRE 40 (1952), 1098–1101](https://doi.org/10.1109/JRPROC.1952.273898) | Classical minimum weighted path length in coding trees, cited for the distinction between minimizing and maximizing the balance index. |

The update used combinations of the author names, “broom”, “tree balance index”, “conjecture”, “weighted leaves”, “single-heavy”, “25”, and the exact titles. The positive result for equal weights changes the source repository's earlier priority assessment. No comparable public proof of the arbitrary-positive-weight classification or the single-heavy phase and threshold theorems was identified in the records checked. This records the scope of the search. A private commit supplies provenance, not an earlier public publication date.

## Authorship, AI assistance and release status

The authorized public byline is **KJye Wang**. AI tools assisted the research workflow in proof exploration, formalization and program development. AI also prepared the English draft and graphics, checked inclusion of hypotheses and the correspondence to Lean statements, and ran the release reproduction and literature checks. This describes assistance across the workflow; the repository does not assign individual historical proof steps to particular participants. Independent human specialist review has not been recorded. The first public commit distributed **Preprint — Version 0.1** on GitHub. Its source tree records the rights information available at first publication. The author subsequently granted the licenses in the Zenodo deposit described below.

## Zenodo archive and dates

The first public GitHub commit was `3b251d8550a7cfd1e800dcc65e9a558d5d52a62d`, recorded on 2026-12-01 at 17:10:35 UTC. GitHub reported repository creation at 17:10:54 UTC and the initial push at 17:11:04 UTC. The latter was December 2 at 02:11:04 JST. Zenodo uses **2026-12-02** as the preprint’s original publication date, consistent with its title page and citation file. [First public commit](https://github.com/WKJye/broom-tree-extrema/commit/3b251d8550a7cfd1e800dcc65e9a558d5d52a62d)

The production Zenodo archive was published on December 2, 2026 (JST), as a preprint. Its version DOI is `10.5281/zenodo.24726107`. The concept DOI `10.5281/zenodo.24726106` covers the series. [Zenodo record](https://zenodo.org/records/24726107) · [Version DOI](https://doi.org/10.5281/zenodo.24726107) · [Concept DOI](https://doi.org/10.5281/zenodo.24726106)

The ZIP contains the 157 original tracked files, including the citation and provenance documents distributed in that commit. The standalone PDF matches the original Git blob. The separately deposited rights notice applies CC BY 4.0 to the author’s paper and research documents and MIT to the author’s Lean and Python code and build scripts. Third-party materials retain their own terms. The repository license file reproduces that notice byte for byte. [Rights notice](../LICENSE)

All four files were downloaded anonymously from the published record and matched their local SHA-256 digests. The manifest lists the PDF, ZIP and rights notice. Its own digest is included here.

| Zenodo file | Bytes | SHA-256 |
|---|---:|---|
| [P01-v0.1.pdf](https://zenodo.org/api/records/24726107/files/P01-v0.1.pdf/content) | 362,009 | `22b21ecac0285f5fccf63dd9cd5a5951d1e8eece94c83ca83832eeb536e38be4` |
| [broom-tree-extrema-v0.1.zip](https://zenodo.org/api/records/24726107/files/broom-tree-extrema-v0.1.zip/content) | 1,021,639 | `c1c4c8ac3d865288ca757121ea1a59c88c74601924487ad3e4d7bd64b6d7a434` |
| [RIGHTS.txt](https://zenodo.org/api/records/24726107/files/RIGHTS.txt/content) | 2,532 | `1c4cdb878d0f171d412446cf1ae32f04f3f21755542c785d2526d871b278751a` |
| [SHA256SUMS.txt](https://zenodo.org/api/records/24726107/files/SHA256SUMS.txt/content) | 250 | `d14168caaf94eb2960e332e4f182b0c1f19eca35e0115c0bbc56a997e823f977` |
