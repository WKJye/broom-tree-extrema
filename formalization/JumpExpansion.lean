import JumpHeadSharp

noncomputable section
namespace HeavyJump
open Real Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

private lemma increasing_if {f g : ℝ → ℝ} (h : ∀ x, 0≤x → HasDerivAt f (g x) x)
    (pos : ∀ x, 0≤x → 0≤g x) : MonotoneOn f (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
  · intro x hx; exact (h x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx; rw [(h x (interior_subset hx)).deriv]; exact pos x (interior_subset hx)

theorem average_second_bounds {w x : ℝ} (hw : 1≤w) (hx : 0<x) :
    0 ≤ (1+log w)+x/(2*w)-E x w ∧
    (1+log w)+x/(2*w)-E x w ≤ x^2/(3*w^2) := by
  let g:=1+log w
  let U := fun y => y*g+y^2/(2*w)-H y w
  let V := fun y : ℝ => y^3/(3*w^2)-U y
  have wp : 0<w := by linarith
  have dU (y : ℝ) (hy : 0≤y) : HasDerivAt U (y/w-HeavyMono.ell y w) y := by
    have h := (((hasDerivAt_id y).mul_const g).add (((hasDerivAt_id y).pow 2).div_const (2*w))).sub
      (HeavyMono.h_dx (show 0<w+y by linarith))
    convert h using 1
    dsimp [HeavyMono.ell,g]; field_simp; ring
  have dV (y : ℝ) (hy : 0≤y) : HasDerivAt V (y^2/w^2-(y/w-HeavyMono.ell y w)) y := by
    have h := (((hasDerivAt_id y).pow 3).div_const (3*w^2)).sub (dU y hy)
    convert h using 1
    dsimp; ring
  have pu (y : ℝ) (hy : 0≤y) : 0 ≤ y/w-HeavyMono.ell y w := by
    apply sub_nonneg.mpr
    have h := HeavyMono.ell_upper (u:=w) (v:=w+y) wp (by linarith)
    simpa [HeavyMono.ell] using h
  have pv (y : ℝ) (hy : 0≤y) : 0≤ y^2/w^2-(y/w-HeavyMono.ell y w) := by
    have lower := HeavyMono.log_lower wp hy
    have den : 0<2*w+y := by linarith
    have e : (2*y)/(2*w+y) ≤ HeavyMono.ell y w := by
      apply (div_le_iff₀ den).mpr
      linarith only [lower,mul_comm (2*w+y) (HeavyMono.ell y w)]
    have a : y/w-y^2/w^2 ≤ 2*y/(2*w+y) := by
      rw [le_div_iff₀ den]
      apply (mul_le_mul_right (sq_pos_of_pos wp)).mp
      rw [show (y/w-y^2/w^2)*(2*w+y)*w^2=(y*w-y^2)*(2*w+y) by field_simp; ring]
      nlinarith only [mul_nonneg (sq_nonneg y) wp.le,pow_nonneg hy 3]
    linarith only [a,e]
  have u := increasing_if dU pu (show 0≤(0:ℝ) by rfl) hx.le hx.le
  have v := increasing_if dV pv (show 0≤(0:ℝ) by rfl) hx.le hx.le
  have u0 : U 0=0 := by simp [U,H]
  have v0 : V 0=0 := by simp [V,u0]
  rw [u0] at u
  rw [v0] at v
  have k : ((1+log w)+x/(2*w)-E x w)*x=x*g+x^2/(2*w)-H x w := by
    unfold E; dsimp [g]; field_simp; ring
  constructor
  · apply (le_of_mul_le_mul_right (b:=0) (c:=((1+log w)+x/(2*w)-E x w)) (a:=x) _ hx)
    rw [k,zero_mul]
    exact u
  · apply (mul_le_mul_right hx).mp
    rw [k]
    rw [show x^2/(3*w^2)*x = x^3/(3*w^2) by ring]
    exact sub_nonneg.mp v

private lemma npositive (m : ℕ) : 0<nVal m := by dsimp [nVal]; positivity

lemma nL_over_W : Tendsto (fun m => nVal m*nLog m/last m) atTop (𝓝 (2*log 2)) := by
  have h : (1/(2*log 2):ℝ)≠0 := by positivity
  simpa [one_div] using last_sharp.inv₀ h

lemma average_correction {j : ℕ → ℝ} {q : ℝ}
    (hj : ∀ᶠ m:ℕ in atTop, 1≤j m ∧ j m≤nVal m)
    (jlim : Tendsto (fun m => j m/nVal m) atTop (𝓝 q)) :
    Tendsto (fun m => (E (j m) (last m)-(1+log (last m)))*nLog m) atTop (𝓝 (q*log 2)) := by
  let b := fun m : ℕ => (j m/(2*last m))*nLog m
  have blim : Tendsto b atTop (𝓝 (q*log 2)) := by
    have z := (jlim.mul nL_over_W).div_const 2
    rw [show q*(2*log 2)/2=q*log 2 by ring] at z
    apply z.congr'
    filter_upwards [last_atTop.eventually_gt_atTop 1] with m hw
    change j m / nVal m*(nVal m*nLog m/last m)/2=_
    dsimp [b]; field_simp [(npositive m).ne',show last m≠0 by linarith] <;> ring
  have elim : Tendsto (fun m => (nVal m)^2/(3*(last m)^2)*nLog m) atTop (𝓝 0) := by
    have z := (nL_over_W.mul n_over_last_zero).div_const 3
    apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa using z).congr
    intro m
    change nVal m*nLog m/last m*(nVal m/last m)/3=_; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto _ _ (𝓝 (q*log 2)) by simpa using blim.sub elim) blim
  all_goals filter_upwards [hj,last_atTop.eventually_gt_atTop 1,nLog_top.eventually_gt_atTop 0] with m hf hw hl
  · have h := (average_second_bounds hw.le (show 0<j m by linarith [hf.1])).2
    have le : (j m)^2 ≤ (nVal m)^2 := sq_le_sq' (by have h0 := npositive m; linarith [hf.1]) hf.2
    have hh := h.trans ((div_le_div_iff_of_pos_right (mul_pos (by norm_num) (sq_pos_of_pos (by linarith : 0<last m)))).mpr le)
    dsimp [b]
    linarith only [mul_le_mul_of_nonneg_right hh hl.le]
  · have h := (average_second_bounds hw.le (show 0<j m by linarith [hf.1])).1
    dsimp [b]; linarith only [mul_nonneg h hl.le]

end HeavyJump
