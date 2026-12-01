import JumpUpper

open Real Set
noncomputable section
namespace HeavyJump

theorem criterion_decreases {m : ℕ} (hm : 1≤m) :
    StrictAntiOn (finiteCriterion m) (Ici (exp 1*((m:ℝ)+1))) := by
  let n := (m:ℝ)+1
  have mp : (1:ℝ)≤m := by exact_mod_cast hm
  have np : 0<n := by dsimp [n];positivity
  have en : n≤exp 1*n := le_mul_of_one_le_left np.le (one_le_exp (by norm_num))
  let f := fun w : ℝ => (1+log w)/(2*w+n)
  have fd (w : ℝ) (hw : exp 1*n≤w) : HasDerivAt f
      ((n/w-2*log w)/(2*w+n)^2) w := by
    have wp : 0<w := np.trans_le (en.trans hw)
    have up := (hasDerivAt_log wp.ne').const_add 1
    have de := ((hasDerivAt_id w).const_mul 2).add_const n
    have e := up.div de (show 2*w+n ≠ 0 by linarith)
    convert e using 1
    dsimp; field_simp [wp.ne',show 2*w+n ≠0 by linarith] <;> ring
  have anti : StrictAntiOn f (Ici (exp 1*n)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro w hw;exact (fd _ hw).continuousAt.continuousWithinAt
    · intro w hw
      have mem : exp 1*n≤w := interior_subset hw
      have wg := en.trans mem
      have wp := np.trans_le wg
      have ge : 1≤log w := by
        rw [←log_exp 1]
        apply log_le_log (exp_pos 1)
        exact (le_mul_of_one_le_right (exp_pos 1).le (by dsimp [n];linarith)).trans mem
      rw [(fd w mem).deriv]
      exact div_neg_of_neg_of_pos (by linarith only [(div_le_one wp).mpr wg,ge]) (sq_pos_of_pos (by linarith))
  intro a ha b hb lt
  have ap : 0<a := np.trans_le (en.trans ha)
  have bp := ap.trans lt
  have first : log (1+(m:ℝ)/b) < log (1+(m:ℝ)/a) := by
    apply log_lt_log (by positivity)
    linarith only [div_lt_div_of_pos_left (show 0<(m:ℝ) by linarith) ap lt]
  have sec := mul_lt_mul_of_pos_left (anti ha hb lt) (show 0<n+2 by linarith)
  dsimp [f] at sec
  dsimp [finiteCriterion]
  change log (1+(m:ℝ)/b)+(n+2)*(1+log b)/(2*b+n)<_
  have h1 (p : ℝ) : (n+2)*(1+log p)/(2*p+n)=(n+2)*((1+log p)/(2*p+n)) := by ring
  rw [h1,h1]
  exact add_lt_add first sec

end HeavyJump
