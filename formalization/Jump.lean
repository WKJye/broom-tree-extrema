import JumpCurvature
import JumpBounds
import JumpGeometry

namespace HeavyJump
noncomputable section
open HeavyJumpGeometry HeavyJumpCurve
set_option autoImplicit false

theorem numerator_third_negative {w : ℝ} (hw : 1 ≤ w) :
    ThirdNegative (fun s : ℕ => F s w) := by
  intro i hi
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h := entropy_third_negative hw (show 1 < (i:ℝ)+1 by linarith)
  simp only [diff,delta,F,H,X,Nat.cast_add,Nat.cast_one] at h ⊢
  ring_nf at h ⊢
  exact h

/-- A different pair of co-optimal nonbinary heads is adjacent, for every actual
logarithmic broom objective and every number of leaves and admissible weight. -/
theorem nonterminal_heads_adjacent {m p q : ℕ} {w : ℝ} (hw : 1 ≤ w)
    (hp : optimal (fun s : ℕ => F s w) (H m w) w m p)
    (hq : optimal (fun s : ℕ => F s w) (H m w) w m q)
    (hp₂ : 2 ≤ p) (hpq : p ≤ q) : q ≤ p+1 :=
  score_optima_adjacent hw (numerator_third_negative hw) hp hq hp₂ hpq

end
end HeavyJump
