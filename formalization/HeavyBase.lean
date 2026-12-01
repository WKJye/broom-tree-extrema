import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

open Real Set
namespace HeavyBase
noncomputable section
def h (w : ℝ) := w * log w
def B (w : ℝ) := h (w+1) - h w
def E (w : ℝ) := h (w+2) - 2*h (w+1) + h w
def q := log 2 / log 3
private theorem hder {w : ℝ} (hw : 0 < w) : HasDerivAt h (log w+1) w := by
  convert (hasDerivAt_id w).mul (Real.hasDerivAt_log hw.ne') using 1
  simp [hw.ne']
private theorem bder {w : ℝ} (hw : 0 < w) : HasDerivAt B (log (w+1)-log w) w := by
  convert ((hder (by linarith : 0<w+1)).comp w ((hasDerivAt_id w).add_const 1)).sub (hder hw) using 1
  ring
theorem B_mono : MonotoneOn B (Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun x hx => (bder hx).continuousAt.continuousWithinAt)
    (fun x hx => (bder (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  exact sub_nonneg.mpr (log_le_log (interior_subset hx) (by linarith))

private theorem trap {a : ℝ} (ha : 0 < a) :
    log (a+1) - log a ≤ (a⁻¹ + (a+1)⁻¹)/2 := by
  let f := fun x : ℝ => (x - x⁻¹)/2 - log x
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt f (((x-1)^2)/(2*x^2)) x := by
    convert (((hasDerivAt_id x).sub (hasDerivAt_inv hx.ne')).div_const 2).sub
      (Real.hasDerivAt_log hx.ne') using 1
    field_simp <;> ring
  have hm : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx; positivity
  have hrat : (1:ℝ) ≤ (a+1)/a := (le_div_iff₀ ha).2 (by linarith)
  have hmain := hm (show (1:ℝ)∈Ioi (0:ℝ) by norm_num)
    (show (a+1)/a ∈ Ioi (0:ℝ) from zero_lt_one.trans_le hrat) hrat
  dsimp [f] at hmain
  rw [log_div (by positivity) ha.ne', inv_div] at hmain
  have alg : ((a+1)/a - a/(a+1))/2 = (a⁻¹+(a+1)⁻¹)/2 := by field_simp; ring
  rw [alg] at hmain
  simpa using hmain

theorem E_bound {w : ℝ} (hw : 1 ≤ w) : E w ≤ 1/(w+2/3) := by
  let f := fun x : ℝ => B x - (log x + log (x+1))/2
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f
      (log (x+1)-log x-(x⁻¹+(x+1)⁻¹)/2) x := by
    convert (bder hx).sub (((Real.hasDerivAt_log hx.ne').add
      ((Real.hasDerivAt_log (by positivity : x+1 ≠ 0)).comp x ((hasDerivAt_id x).add_const 1))).div_const 2) using 1
    ring
  have hm : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    exact sub_nonpos.mpr (trap (interior_subset hx))
  have hp : 0 < w := by linarith
  have hh := hm (show w ∈ Ioi (0:ℝ) from hp) (show w+1 ∈ Ioi (0:ℝ) from (by linarith : 0<w+1))
    (show w≤w+1 by linarith)
  have p₁ := trap hp
  have p₂ := trap (by linarith : 0 < w+1)
  dsimp [f,B] at hh
  rw [show w+1+1=w+2 by ring] at hh p₂
  calc
    E w ≤ (w⁻¹+2*(w+1)⁻¹+(w+2)⁻¹)/4 := by unfold E; linarith
    _ ≤ 1/(w+2/3) := by
      have h1 : 0 < w+1 := by linarith
      have h2 : 0 < w+2 := by linarith
      have h3 : 0 < 3*w+2 := by linarith
      rw [show (1:ℝ)/(w+2/3)=3/(3*w+2) by field_simp; ring]
      field_simp
      apply (div_le_div_iff₀ (by positivity) h3).2
      nlinarith [sq_nonneg (w-1)]

theorem base_strict {w : ℝ} (hw : 1 ≤ w) :
    (w+q) * E w < 2*(1-q)*B w := by
  have hp : 0 < q := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))
  have hq : q < 7/11 := by
    have hlog := log_lt_log (by norm_num : (0:ℝ)<2^11) (by norm_num : (2:ℝ)^11<3^7)
    rw [log_pow, log_pow] at hlog
    unfold q
    apply (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<3))).2
    push_cast at hlog; linarith
  have hb := B_mono (show (1:ℝ) ∈ Ioi (0:ℝ) by norm_num)
    (show w ∈ Ioi (0:ℝ) from zero_lt_one.trans_le hw) hw
  have hone : B 1 = 2 * log 2 := by norm_num [B,h]
  rw [hone] at hb
  have hL : (11:ℝ)/16 < log 2 := by linarith [Real.log_two_gt_d9]
  have hR : 1 < 2*(1-q)*B w := by
    calc
      1 = 2*(1-(7:ℝ)/11)*(2*(11/16)) := by norm_num
      _ < 2*(1-q)*B w := by gcongr <;> linarith
  refine lt_trans ?_ hR
  calc
    (w+q)*E w ≤ (w+q)*(1/(w+2/3)) :=
      mul_le_mul_of_nonneg_left (E_bound hw) (by linarith)
    _ < 1 := by
      rw [← mul_div_assoc, mul_one, div_lt_one (by linarith : 0<w+2/3)]
      linarith
end
end HeavyBase
