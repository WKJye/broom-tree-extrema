# Theorem-to-evidence map

The two registers below give the original proof, public module and named Lean declaration, the scope of each formal statement, external mathematical inputs, and the associated finite checks. The numbers are the section numbers in the manuscript.

| §§ | Result | Detailed register |
|---|---|---|
| 2–3 | Index, local replacement, all positive weights, all optimal placements, ties, computation and star exclusion | [Prescribed positive weights](map-global.md#prescribed-positive-leaf-weights) |
| 4 | Equal-weight conjecture, uniqueness, half-head bound, monotonicity, prior asymptotics | [Equal weights](map-global.md#equal-weights) |
| 5 | Single-heavy reduction, strict pairwise crossing, monotonicity, exact thresholds and the 25-leaf boundary | [Phase results and index conventions](map-phase.md) |
| 6 | Finite-ratio handle scale, lattice oscillations, last threshold and predecessor | [Threshold asymptotics](map-phase.md) |
| 7 | Heterogeneous terminal head and the four-leaf alternation | [Heterogeneous weights](map-global.md#heterogeneous-background) |
| 8 | Strict rational intervals for all switches through 128 leaves; two larger endpoint comparisons | [Finite table and source records](map-phase.md) and [reproduction report](verification_report.md) |

The explicit sufficient bound in §8 follows from the preceding proved scalar criterion; the short inequality is given in the paper. The running-time analysis uses exact-real operations and a comparison sort. Computational samples and plots have their indicated finite coverage. See the [formal build and axiom audit](formal-audit.md) for the statements actually checked and the [provenance record](provenance.md) for the literature comparison.

## Original proof locators

These are the paths at the full private source revision in the [provenance record](provenance.md). The public manuscript supplies the proofs in English.

- `证明/01_等权树的全局扫帚结构.pdf`
- `证明/02_等权最优头.md`
- `证明/05_不等叶权的排列与星形排除.md`
- `证明/06_单重叶全局结构.md`
- `证明/07_头长单调与单向交叉.md`
- `证明/08_跳跃与25叶分界.md`
- `证明/09_有限叶数的临界权重.md`
- `证明/10_首次阈值渐近与柄长.md`
- `证明/11_末次阈值与跳幅渐近.md`
- `证明/附表_有限叶数相图.md`
