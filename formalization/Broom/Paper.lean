import Broom.Tree
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Broom

open scoped BigOperators

noncomputable section

/-- Magnitude of all descendants of an internal node, for a positive common leaf weight. -/
def paperWeight {d : ℕ} (s : Fin d → ℕ) (w : ℝ) : ℝ := ((∑ i, s i : ℕ) : ℝ) * w

/-- Proportion of all descendant weight in the `i`-th child subtree. -/
def paperProb {d : ℕ} (s : Fin d → ℕ) (w : ℝ) (i : Fin d) : ℝ :=
  ((s i : ℝ) * w) / paperWeight s w

/-- Sum of `-p log_d p` as in Eq. (4), with unit relative sizes at the leaves. -/
def paperEntropy {d : ℕ} (s : Fin d → ℕ) (w : ℝ) : ℝ :=
  ∑ i, -(paperProb s w i * Real.logb d (paperProb s w i))

theorem weighted_entropy_eq {d : ℕ} (hd : 2 ≤ d) (s : Fin d → ℕ)
    (hs : ∀ i, 1 ≤ s i) {w : ℝ} (hw : 0 < w) :
    paperWeight s w * paperEntropy s w = w * rootCost s := by
  let m : ℝ := ((∑ i, s i : ℕ) : ℝ)
  have hsumNat := Tree.arity_le_sum hs
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (show 0 < ∑ i, s i by omega)
  have hbase : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hprob (i : Fin d) : paperProb s w i = (s i : ℝ) / m := by
    exact mul_div_mul_right _ _ hw.ne'
  have hterm (i : Fin d) : m * (-(paperProb s w i * Real.logb d (paperProb s w i))) =
      ((s i : ℝ) * Real.log m - h (s i)) / Real.log d := by
    have hsi : 0 < (s i : ℝ) := by exact_mod_cast (show 0 < s i from hs i)
    rw [hprob, Real.logb, Real.log_div hsi.ne' hm.ne', h]
    field_simp [hm.ne', hbase.ne']
    ring
  have hscore : m * paperEntropy s w = rootCost s := by
    rw [paperEntropy, Finset.mul_sum]
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    change (∑ i, (s i : ℝ)) * Real.log m - (∑ i, h (s i)) = m * Real.log m - (∑ i, h (s i))
    simp [m]
  change (m * w) * paperEntropy s w = w * rootCost s
  rw [← hscore]
  ring

namespace Tree

/-- Numerator of Eq. (5): sum over internal nodes of descendant weight times local entropy. -/
def paperNumerator (t : Tree) (w : ℝ) : ℝ :=
  Tree.rec 0 (fun _ c vals => paperWeight (fun i => (c i).leaves) w *
    paperEntropy (fun i => (c i).leaves) w + ∑ i, vals i) t

/-- Denominator of Eq. (5): total descendant weight counted at all internal nodes. -/
def paperDenominator (t : Tree) (w : ℝ) : ℝ :=
  Tree.rec 0 (fun _ c vals => paperWeight (fun i => (c i).leaves) w + ∑ i, vals i) t

/-- The weighted average in Eq. (5). As for `J`, division gives zero on the single leaf. -/
def paperJ (t : Tree) (w : ℝ) : ℝ := t.paperNumerator w / t.paperDenominator w

theorem paperNumerator_eq (t : Tree) {w : ℝ} (hw : 0 < w) : t.paperNumerator w = w * t.A := by
  induction t with
  | leaf => simp [paperNumerator]
  | node k c ih =>
    change paperWeight (fun i => (c i).leaves) w * paperEntropy (fun i => (c i).leaves) w +
      (∑ i, (c i).paperNumerator w) = w * (node k c).A
    rw [weighted_entropy_eq (by omega : 2 ≤ k+2) _ (fun i => (c i).one_le_leaves) hw, A_node]
    simp_rw [ih]
    rw [← Finset.mul_sum, mul_add]

theorem paperDenominator_eq (t : Tree) (w : ℝ) : t.paperDenominator w = w * t.B := by
  induction t with
  | leaf => simp [paperDenominator]
  | node k c ih =>
    change paperWeight (fun i => (c i).leaves) w + (∑ i, (c i).paperDenominator w) = w * (node k c).B
    rw [B_node, paperWeight]
    simp_rw [ih]
    rw [← Finset.mul_sum, mul_add]
    ring

theorem paperJ_eq (t : Tree) {w : ℝ} (hw : 0 < w) : t.paperJ w = t.J := by
  rw [paperJ, paperNumerator_eq t hw, paperDenominator_eq, J]
  exact mul_div_mul_left _ _ hw.ne'

end Tree
end
end Broom
