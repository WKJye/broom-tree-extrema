# Verification report · Preprint 0.1

## Scope and source

The release uses source revision `d351da7e89af23a164b573d0624170869d1a4b00`. The public copy was assembled independently of the source history. All 99 mathematical Lean modules match the SHA-256 inventory of the committed originals. The [theorem map](theorem_mapping.md) identifies each mathematical statement, the arguments supplying it, the naming conventions and the coverage of each check.

## Computational reproduction

The following checks were run on 2026-12-02 from the release sources with Python assertions enabled.

| Check | Result |
|---|---|
| Complete one-heavy envelopes | The interval generator recomputed all 127 cases from 2 through 128 leaves. It returned 3,424 disjoint switch brackets in total. Both physical head sizes and both rational endpoints of every row agreed with the committed source CSV, after translating the column headings. Each leaf count has an unbroken winner chain terminating in head two. A tail bound extends each diagram to every real weight at least one. |
| Large leaf counts | Independent endpoint runs for 1,000 and 10,000 leaves reproduced all four archived rational brackets. The first switches were 621 to 620 and 6,658 to 6,657, respectively. The last switches were 142 to 2 and 1,184 to 2. Only these two endpoints per leaf count are certified here. |
| Binding of tables to Lean | `check_tables.py` read the 16 `PhaseDataNN.lean` files and `PhaseLargeData.lean`. All 3,428 records matched after conversion from ordinary leaf/head counts to total counts. Width throughout is at most 0.0000000001. |
| Analytic 25-leaf cutoff | `check_jump_25.py` established the four strict bounds with respective margins greater than 19, 63, 20 and 764 millionths. The 24-leaf three-head interval has width approximately 0.03738045. Head three is skipped for 25 leaves. |
| Arbitrary positive weights | The two-level replacement passed 240 independent rational interval checks. On four specified inputs with 4, 5, 6 and 7 labelled leaves the all-tree recursion checked 26, 236, 2,752 and 39,208 trees. All minimizing labelled realizations in these cases are covered by the sorted-head theorem. The last case has two labelled minimizers. |
| Heterogeneous counterexample | Independently evaluated all 26 unordered labelled trees at each of weights 21, 25, 50, 8000 on background (2,4,20). Positive certified gaps separate the respective unique head sizes 2, 3, 2, 3 from all competitors. This proves a crossing in each intervening open interval. The plotted interpolating curves are illustrative. |
| Finite half-head check | All 30 integer power comparisons in the equal-weight proof, for head sizes 2–31, were strictly positive in the indicated orientation. |
| Generated displays | A second run of both figure generators and the threshold-table formatter reproduced the five vector PDFs and two generated TeX tables byte-for-byte in the tested Python 3.14, Matplotlib 3.11.2 and NumPy 2.5.5 environment. |

Certificate SHA-256 values:

```text
ef0d156eafa6b5b5184f33fbf58055110ab41db5b18f2169ab06cef3880fafe0  switches.csv
08184c27c426ec0638fe6c6f42fe7a7b0c17f54f1049eddb75c0697763bc323d  large-endpoints.csv
```

## Formal checks

The release build used Lean 4.19.0 with pinned mathlib and its transitive packages. Locally cached external dependencies matched their locked commits. Project mathematical modules were built from source in a new local build directory. All 2,082 theorem declarations in 99 modules passed the axiom audit. The allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. The public project contains no mathematical use of `sorry`, user-declared axioms or `native_decide`. Independent kernel replay accepted all 2,887 logical declarations in the 99 modules. A second run reproduced the type and axiom transcripts for all 70 selected declarations byte-for-byte. See the [formal audit](formal-audit.md) and the [counts by module](formal-counts.tsv).

The formal tree statements, score scaling and endpoint conventions were checked against the written theorems. The four-leaf finite-type classification bridge, the exact-real complexity count and the distribution of the weighted-path denominator over leaf depths are also explained in the English proofs. The publication does not rely on a machine proof of its own LaTeX text. The prior asymptotic theorem for equal weights is attributed to the original preprint.

## Typesetting and review

The manuscript was compiled with Tectonic 0.17.0, including BibTeX and the cross-reference reruns. The 19-page PDF has a KJye Wang byline and author field, five figures, two numbered tables and five references. Every page was rendered and checked. The normal build script was then run from a separate directory populated only with the intended public Git files. The rebuilt PDF matched the distributed PDF in extracted text and rendered pixels on every page. The log and bibliography were inspected for unresolved citations and labels, missing glyphs and overflowing boxes. No unresolved references, missing characters or overflowing boxes remained. The archived PDF SHA-256 is `22b21ecac0285f5fccf63dd9cd5a5951d1e8eece94c83ca83832eeb536e38be4`.

The theorem statements and proofs were compared with the mathematical source and the formal declarations. Particular checks included strictness in the local two-level improvement, equal-weight ties, the one-way crossing derivative, the 24/25 endpoint inequalities and the rounding and second-order constants. These were AI-assisted checks. Independent specialist review and an author's final submission review remain outstanding. The scope of the literature check, including the prior equal-weight theorem published on 2026-11-29, is recorded in [provenance.md](provenance.md).
