import JumpBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace HeavyJump
open Set
noncomputable section
set_option autoImplicit false
private def bin (x : ℝ) := (x*Real.log x-(x-1)*Real.log (x-1))/x
private def wt (m w : ℝ) := m*(w+(m+1)/2)
private def cm (m w : ℝ) := H m w / wt m w

private lemma bin_d {x : ℝ} (hx : 1<x) : HasDerivAt bin (-Real.log (x-1) / x^2) x := by
  have h0 : x ≠ 0 := by linarith
  have h1 : x-1 ≠ 0 := by linarith
  have a := hasDerivAt_id x
  have b := a.sub_const 1
  have h := ((a.mul (a.log h0)).sub (b.mul (b.log h1))).div a h0
  convert h using 1
  dsimp
  field_simp
  ring

private lemma bin_anti : StrictAntiOn bin (Ici 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (2:ℝ))
  · intro x hx
    exact (bin_d (by linarith [hx.out] : 1<x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(bin_d (by linarith [hx.out] : 1<x)).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos (by linarith [hx.out])))
      (sq_pos_of_pos (by linarith [hx.out]))

private lemma wt_pos {m w : ℝ} (hm : 0<m) (hw : 1≤w) : 0 < wt m w :=
  mul_pos hm (by linarith)
private lemma rec_cm {m w : ℝ} (hm : 0<m) (hw : 1≤w) :
    cm (m+1) w * (wt m w+(w+m+1)) =
      cm m w * wt m w + bin (w+m+1)*(w+m+1) := by
  have h0 := (wt_pos hm hw).ne'
  have h1 := (wt_pos (m:=m+1) (by linarith) hw).ne'
  have hy : w+m+1 ≠ 0 := by linarith
  have hidx : wt m w+(w+m+1)=wt (m+1) w := by unfold wt; ring
  unfold cm
  rw [hidx,div_mul_cancel₀ _ h1,div_mul_cancel₀ _ h0]
  unfold bin H
  rw [div_mul_cancel₀ _ hy,show w+(m+1)=w+m+1 by ring]
  simp only [add_sub_cancel_right]
  ring

private lemma bin_below {w : ℝ} (hw : 1≤w) (m : ℕ) (hm : 1≤m) :
    bin (w+m+1) < cm m w := by
  induction m,hm using Nat.le_induction with
  | base =>
    have h : cm 1 w = bin (w+1) := by simp [cm,bin,H,wt] 
    rw [Nat.cast_one,h]
    exact bin_anti (by exact (show 2≤w+1 by linarith)) (by exact (show 2≤w+1+1 by linarith)) (by linarith)
  | succ m hm ih =>
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have rec := rec_cm (m:=(m:ℝ)) (by linarith) hw
    have a := mul_lt_mul_of_pos_right ih (wt_pos (by linarith : 0<(m:ℝ)) hw)
    have wt1 : 0<wt (m:ℝ) w+(w+(m:ℝ)+1) :=
      add_pos (wt_pos (by linarith) hw) (by linarith)
    have v : bin (w+(m:ℝ)+1) < cm ((m:ℝ)+1) w := by
      apply (mul_lt_mul_iff_of_pos_right wt1).mp
      linarith only [a,rec]
    rw [Nat.cast_succ]
    refine lt_trans (bin_anti (show 2≤w+(m:ℝ)+1 by linarith)
      (show 2≤w+((m:ℝ)+1)+1 by linarith) (by linarith)) v

private lemma cm_succ_lt {w : ℝ} (hw : 1≤w) (m : ℕ) (hm : 1≤m) :
    cm ((m:ℝ)+1) w < cm m w := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht := bin_below hw m hm
  have a := mul_lt_mul_of_pos_right ht (show 0<w+(m:ℝ)+1 by linarith)
  have r := rec_cm (m:=(m:ℝ)) (by linarith) hw
  have wt1 : 0<wt (m:ℝ) w+(w+(m:ℝ)+1) :=
    add_pos (wt_pos (by linarith) hw) (by linarith)
  apply (mul_lt_mul_iff_of_pos_right wt1).mp
  linarith only [a,r]

/-- At fixed heavy-leaf weight, the actual binary caterpillar score strictly drops
whenever at least one leaf is added. Here m is the number of ordinary leaves. -/
theorem caterpillar_score_decreases {w : ℝ} (hw : 1≤w) {a b : ℕ} (ha : 1≤a) (hab : a<b) :
    C ((b:ℝ)+1) w < C ((a:ℝ)+1) w := by
  have he (m : ℝ) : C (m+1) w = cm m w := by simp [C,cm,wt]
  rw [he,he]
  induction b,hab using Nat.le_induction with
  | base => simpa using cm_succ_lt hw a ha
  | succ b hab ih =>
    rw [Nat.cast_succ]
    exact lt_trans (cm_succ_lt hw b (by omega)) ih

end
end HeavyJump
