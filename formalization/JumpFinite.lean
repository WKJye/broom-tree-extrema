import JumpThreshold
open Filter Topology Set Real

namespace HeavyJump
noncomputable section
set_option autoImplicit false

private lemma normalized_H (s : ℝ) (hs : 1≤s) :
    Tendsto (fun w => H s w / log w) atTop (𝓝 s) := by
  have up : Tendsto (fun w : ℝ => s + (2*s)/log w) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
      Tendsto (fun w : ℝ => (2*s)/log w) atTop (𝓝 0))
  have bounds : ∀ᶠ w : ℝ in atTop, s ≤ H s w/log w ∧ H s w/log w ≤ s+(2*s)/log w := by
    filter_upwards [eventually_ge_atTop s,eventually_gt_atTop (1:ℝ)] with w hw h1
    have lw := log_pos h1
    have wp : 0<w := by linarith
    have sp : 0<s := by linarith
    have ep := HeavyMono.ell_pos (x:=s) h1.le sp
    have eu : HeavyMono.ell s w ≤ s/w := by
      have e := HeavyMono.ell_upper (u:=w) (v:=w+s) wp (by linarith)
      simpa [HeavyMono.ell] using e
    have ehi : (w+s)*HeavyMono.ell s w ≤ 2*s := by
      calc
        _ ≤ (w+s)*(s/w) := mul_le_mul_of_nonneg_left eu (by linarith)
        _ ≤ 2*s := by
          rw [← mul_div_assoc]
          apply (div_le_iff₀ wp).mpr
          nlinarith only [mul_nonneg sp.le (sub_nonneg.mpr hw)]
    have rel : H s w=s*log w+(w+s)*HeavyMono.ell s w := HeavyMono.h_expand s w
    rw [rel]
    constructor
    · apply (le_div_iff₀ lw).mpr
      linarith only [mul_nonneg (show 0 ≤ w+s by linarith) ep.le]
    · rw [add_div,mul_div_cancel_right₀ _ lw.ne']
      exact add_le_add_left ((div_le_div_iff_of_pos_right lw).mpr ehi) _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (bounds.mono fun _ v => v.1) (bounds.mono fun _ v => v.2)

private lemma score_scale (s b c : ℝ) (hs : 1≤s) (hb : b ≠ 0) :
    Tendsto (fun w => (H s w/(b*(w+c)))*(w/log w)) atTop (𝓝 (s/b)) := by
  have e : Tendsto (fun w : ℝ => 1+c/w) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun w : ℝ => c/w) atTop (𝓝 0))
  have h' := ((normalized_H s hs).div_const b).div e one_ne_zero
  apply (show Tendsto (fun w : ℝ => (H s w/log w/b)/(1+c/w)) atTop (𝓝 (s/b)) by simpa using h').congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop (-c)] with w hw hc
  have h0 : w≠0 := by linarith
  have lc := (log_pos hw).ne'
  have wc : w+c≠0 := by linarith
  have ww : 1+c/w≠0 := by
    intro h
    have hh := (div_eq_iff h0).mp (show c/w = -1 by linarith)
    linarith
  field_simp <;> ring_nf <;> simp

private lemma head_limit_lt {s : ℕ} (hs : 2≤s) :
    (1-log 2/log (1+(s:ℝ)))*((s:ℝ)/((s:ℝ)-1))<1 := by
  have sp : (2:ℝ)≤s := by exact_mod_cast hs
  have natlt : s+1<2^s := by
    induction s,hs using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; have e := i.lt_two_pow_self; omega
  have reallt : 1+(s:ℝ)<(2:ℝ)^s := by
    rw [add_comm]; exact_mod_cast natlt
  have lr := Real.log_lt_log (by linarith : 0<1+(s:ℝ)) reallt
  rw [Real.log_pow] at lr
  have lp := Real.log_pos (show 1<1+(s:ℝ) by linarith)
  have dp : 0<(s:ℝ)-1 := by linarith
  rw [← mul_div_assoc,div_lt_iff₀ dp]
  have v : (1-log 2 / log (1+(s:ℝ)))*(s:ℝ) = ((log (1+(s:ℝ))-log 2)*(s:ℝ))/log (1+(s:ℝ)) := by field_simp
  rw [v,div_lt_iff₀ lp]
  linarith

/-- For each individual nonbinary candidate there is a finite weight beyond
which the two-leaf head strictly dominates it. -/
theorem eventually_binary_beats {m s : ℕ} (hs : 2≤s) (hsm : s≤m) :
    ∀ᶠ w : ℝ in atTop, broomScore m 1 w < broomScore m s w := by
  have sp : (2:ℝ)≤s := by exact_mod_cast hs
  have mp : (s:ℝ)≤m := by exact_mod_cast hsm
  have N := score_scale (m:ℝ) (m:ℝ) (((m:ℝ)+1)/2) (by linarith) (by linarith)
  have Cn : Tendsto (fun w => C ((m:ℝ)+1) w*(w/log w)) atTop (𝓝 1) := by
    simpa [C,div_self (show (m:ℝ)≠0 by linarith)] using N
  have D := score_scale (s:ℝ) ((s:ℝ)-1) ((s:ℝ)/2) (by linarith) (by linarith)
  have Ta : Tendsto (fun w => T s w*(w/log w)) atTop
      (𝓝 ((1-log 2/log (1+(s:ℝ)))*((s:ℝ)/((s:ℝ)-1)))) := by
    apply (D.const_mul (1-log 2/log (1+(s:ℝ)))).congr
    intro w; unfold T F; ring
  filter_upwards [Ta.eventually_lt Cn (head_limit_lt hs),eventually_gt_atTop (1:ℝ)] with w h hw
  apply (competition hw.le hs hsm).1.mpr
  exact lt_of_mul_lt_mul_right h (div_pos (by linarith) (log_pos hw)).le

/-- Eventual simultaneous uniqueness of the caterpillar, for every finite leaf count. -/
theorem eventually_binary (m : ℕ) :
    ∀ᶠ w : ℝ in atTop, ∀ s : ℕ, 2≤s → s≤m → broomScore m 1 w < broomScore m s w := by
  have aux (j : ℕ) : ∀ᶠ w : ℝ in atTop, ∀ s : ℕ, 2≤s → s≤m → s≤j →
      broomScore m 1 w < broomScore m s w := by
    induction j with
    | zero => exact Filter.Eventually.of_forall fun _ s hs _ hj => by omega
    | succ j ih =>
      by_cases hj : 2≤j+1 ∧ j+1≤m
      · filter_upwards [ih,eventually_binary_beats hj.1 hj.2] with w h e s hs hm hj'
        rcases lt_or_eq_of_le hj' with h'|h'
        · exact h s hs hm (by omega)
        · simpa [h'] using e
      · exact ih.mono (fun w h s hs hm hjs => h s hs hm (by omega))
  exact (aux m).mono (fun w h s hs hm => h s hs hm hm)

end
end HeavyJump
