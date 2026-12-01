import HeavyRecurrence
import HeavyBase

noncomputable section
open Real
namespace WeightedBroom.Structure

theorem value_base {w : ℝ} (hw : 1≤w) (r : ℝ) :
    V w r 1+V w r 3 ≤ 2*V w r 2 := by
  let b := HeavyBase.B w
  let e := HeavyBase.E w
  let q := HeavyBase.q
  let c := log 2
  have cpos : 0<c := log_pos (by norm_num)
  have bb := HeavyBase.base_strict hw
  change (w+q)*e<2*(1-q)*b at bb
  have t2 : V w r 2=b/c-r*(w+1) := by
    rw [V_two]; unfold star M
    simp [b,c,HeavyBase.B,HeavyBase.h,h]; ring_nf
  have step3 : step w r 3=(b+e)/c-r*(w+2) := by
    unfold step g M
    dsimp [b,e,c,HeavyBase.B,HeavyBase.E,HeavyBase.h,h]; norm_num; ring_nf
  have star3 : star w r 3=q*(2*b+e)/c-r*(w+2) := by
    unfold star M
    dsimp [b,e,c,q,HeavyBase.B,HeavyBase.E,HeavyBase.h,HeavyBase.q,h]
    norm_num
    field_simp; ring_nf
  change 0+V w r 3≤_
  rw [zero_add,V_rec _ _ (by decide : 2≤3)]
  simp only [show 3-1=2 by decide,t2,step3,star3]
  by_cases hrc : e≤r*c
  · apply (min_le_right _ _).trans
    apply (mul_le_mul_right cpos).mp
    field_simp
    nlinarith only [hrc]
  · apply (min_le_left _ _).trans
    apply (mul_le_mul_right cpos).mp
    field_simp
    nlinarith only [bb,mul_le_mul_of_nonneg_left (le_of_not_ge hrc) (show 0≤w by linarith)]

theorem value_midpoint {w : ℝ} (hw : 1≤w) (r : ℝ) {n : ℕ} (hn : 1≤n) :
    V w r n+V w r (n+2) ≤ 2*V w r (n+1) :=
  discr_concave_of_base hw (value_base hw r) (fun _ hn => star_midpoint hw r hn) n hn

end WeightedBroom.Structure
