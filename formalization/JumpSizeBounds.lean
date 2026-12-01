import JumpLast

noncomputable section
namespace HeavyJump
open Real Set Filter Topology
set_option autoImplicit false

def E (s w : ℝ) := H s w / s

theorem E_head_mono {w : ℝ} (hw : 1≤w) :
    MonotoneOn (fun x => E x w) (Ici 1) := by
  have d (x : ℝ) (hx : 1≤x) :
      HasDerivAt (fun x => E x w) ((x-w*HeavyMono.ell x w)/x^2) x := by
    have h0 : x≠0 := by linarith
    have h := (HeavyMono.h_dx (show 0<w+x by linarith)).div (hasDerivAt_id x) h0
    convert h using 1
    dsimp [HeavyMono.h,HeavyMono.ell]
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici (1:ℝ))
  · intro x hx; exact (d x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (d x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have h1 : 1≤x := interior_subset hx
    rw [(d x h1).deriv]
    have z := HeavyMono.ell_upper (u:=w) (v:=w+x) (by linarith) (by linarith)
    have h0 : w>0 := by linarith
    have e : HeavyMono.ell x w ≤ x/w := by simpa [HeavyMono.ell] using z
    have t := (le_div_iff₀ h0).mp e
    exact div_nonneg (by linarith only [t,mul_comm w (HeavyMono.ell x w)]) (sq_nonneg _)

theorem entropy_average_bounds {s w : ℝ} (hs : 1≤s) (hw : 1≤w) :
    1+log w ≤ E s w ∧ E s w ≤ 1+log (w+s) := by
  have h0 : 0<w := by linarith
  have p : 0<w+s := by linarith
  have sp : 0<s := by linarith
  have lower := HeavyMono.ell_upper (u:=w+s) (v:=w) p h0
  have upper := HeavyMono.ell_upper (u:=w) (v:=w+s) h0 p
  have lo := (le_div_iff₀ p).mp lower
  have hi := (le_div_iff₀ h0).mp upper
  unfold E H
  constructor
  · apply (le_div_iff₀ sp).mpr; linarith only [lo]
  · apply (div_le_iff₀ sp).mpr; linarith only [hi]

lemma log_per_leaf_anti : AntitoneOn (fun x : ℝ => log (1+x)/x) (Ici 1) := by
  have d (x : ℝ) (hx : 1≤x) : HasDerivAt (fun y : ℝ => log (1+y)/y)
      ((x/(1+x)-log (1+x))/x^2) x := by
    have h := (((hasDerivAt_id x).const_add 1).log (by linarith : 1+x≠0)).div
      (hasDerivAt_id x) (show x≠0 by linarith)
    convert h using 1
    dsimp; ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici (1:ℝ))
  · intro x hx; exact (d x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (d x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have h1 : 1≤x := interior_subset hx
    rw [(d x h1).deriv]
    have h := one_sub_inv_le_log_of_pos (show 0<1+x by linarith)
    have z : 1-(1+x)⁻¹=x/(1+x) := by field_simp [show 1+x≠0 by linarith]
    rw [z] at h
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)

theorem terminal_size_inequality {m s : ℕ} (hm : 4≤m) (hs : 2≤s)
    (hb : wins m s (last m)) :
    (log 2 - log (1+(s:ℝ))/(s:ℝ)) * (2*last m+((m:ℝ)+1)) ≤
      (1-1/(s:ℝ))*(((m:ℝ)+1)-(s:ℝ))*log (1+(s:ℝ)) := by
  let w := last m
  let n := (m:ℝ)+1
  have hs' : (2:ℝ)≤s := by exact_mod_cast hs
  have hsm : (s:ℝ)≤m := by exact_mod_cast hb.2.1
  obtain ⟨hw,hc,_⟩ := last_spec hm
  have e := terminal_eq_challenger hw hc hs hb
  have l : 0<log (1+(s:ℝ)) := log_pos (by linarith)
  have mp : 0<(m:ℝ) := by linarith
  have sp : 0<(s:ℝ) := by linarith
  have wp : 1≤w := hw
  have d1 : 0<((s:ℝ)-1)*(w+(s:ℝ)/2) := mul_pos (by linarith) (by linarith)
  have d2 : 0<(m:ℝ)*(w+n/2) := mul_pos mp (by dsimp [n];linarith)
  let A := 1-log 2/log (1+(s:ℝ))
  have Epos : 0<E s w := by
    have e1 := (entropy_average_bounds (s:=(s:ℝ)) (by linarith) wp).1
    linarith [log_nonneg wp]
  have av := E_head_mono wp (show 1≤(s:ℝ) by linarith) (show 1≤(m:ℝ) by linarith) hsm
  have eq : A*H s w / (((s:ℝ)-1)*(w+(s:ℝ)/2)) = H m w/((m:ℝ)*(w+n/2)) := by
    simpa [A,T,F,C,n,w] using e
  have eH (k : ℝ) (hk : 0<k) : H k w=E k w*k := by rw [E,div_mul_cancel₀ _ hk.ne']
  have ce := (div_eq_div_iff d1.ne' d2.ne').mp eq
  rw [eH _ mp,eH _ sp] at ce
  have le : E s w * (((s:ℝ)-1)*(w+(s:ℝ)/2)) ≤ E m w*(((s:ℝ)-1)*(w+(s:ℝ)/2)) :=
    mul_le_mul_of_nonneg_right av d1.le
  have algebra : A*(s:ℝ)*(w+n/2) ≥ ((s:ℝ)-1)*(w+(s:ℝ)/2) := by
    apply (mul_le_mul_right (mul_pos Epos mp)).mp
    linarith only [mul_le_mul_of_nonneg_right le mp.le,ce]
  dsimp [A] at algebra
  change (log 2-log (1+(s:ℝ))/(s:ℝ))*(2*w+n) ≤ (1-1/(s:ℝ))*(n-(s:ℝ))*log (1+(s:ℝ))
  have aid : (1-log 2/log (1+(s:ℝ)))*(s:ℝ)*(w+n/2)*log (1+(s:ℝ)) =
      (log (1+(s:ℝ))-log 2)*(s:ℝ)*(w+n/2) := by field_simp; ring
  have hmul := mul_le_mul_of_nonneg_right algebra l.le
  rw [aid] at hmul
  apply (mul_le_mul_right sp).mp
  have aa : (log 2-log (1+(s:ℝ))/(s:ℝ))*(2*w+n)*(s:ℝ) = (log 2*(s:ℝ)-log (1+(s:ℝ)))*(2*w+n) := by field_simp
  have bb : (1-1/(s:ℝ))*(n-(s:ℝ))*log (1+(s:ℝ))*(s:ℝ) = ((s:ℝ)-1)*(n-(s:ℝ))*log (1+(s:ℝ)) := by field_simp
  rw [aa,bb]
  linear_combination 2*hmul

lemma margin : 1/8 < log 2 - log 3/2 := by
  have h := log_lt_sub_one_of_pos (by norm_num : 0<(3/4:ℝ)) (by norm_num : (3/4:ℝ)≠1)
  rw [log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,log_pow] at h
  norm_num1 at h
  linarith only [h]

lemma relaxed {m s : ℕ} (hm : 4≤m) (hs : 2≤s) (hb : wins m s (last m)) :
    (log 2 - log (1+(s:ℝ))/(s:ℝ)) * (2*last m) ≤ ((m:ℝ)+1)*log (1+(s:ℝ)) := by
  let n := (m:ℝ)+1
  let L := log (1+(s:ℝ))
  have sp : (2:ℝ)≤s := by exact_mod_cast hs
  have sm : (s:ℝ)≤m := by exact_mod_cast hb.2.1
  have q := log_per_leaf_anti (show 1≤(2:ℝ) by norm_num) (show 1≤(s:ℝ) by linarith) sp
  change L/(s:ℝ) ≤ log (1+(2:ℝ))/2 at q
  norm_num1 at q
  have marg : 0 ≤ log 2 - L/s := by linarith only [q,margin]
  have lpos : 0≤L := log_nonneg (by linarith)
  have h := terminal_size_inequality hm hs hb
  change (log 2-L/s)*(2*last m+n) ≤ (1-1/(s:ℝ))*(n-s)*L at h
  change (log 2-L/s)*(2*last m) ≤ n*L
  calc
    _ ≤ (log 2-L/s)*(2*last m+n) := by apply mul_le_mul_of_nonneg_left _ marg; dsimp [n]; linarith
    _ ≤ (1-1/(s:ℝ))*(n-s)*L := h
    _ ≤ n*L := by
      apply mul_le_mul_of_nonneg_right _ lpos
      calc
        _ ≤ 1*(n-(s:ℝ)) := mul_le_mul_of_nonneg_right (sub_le_self 1 (show 0 ≤ 1/(s:ℝ) by positivity)) (by dsimp [n];linarith)
        _ ≤ n := by linarith

lemma logPerLeaf_zero :
    Tendsto (fun s:ℝ => log (1+s)/s) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num)
  have u : Tendsto (fun s : ℝ => s+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  simpa [Function.comp_def,add_comm,sub_eq_add_neg] using h1.comp u

/-- Finite safe upper bound with the true last threshold. -/
theorem finite_last_bound {m : ℕ} (hm : 4≤m) :
    last m < 4*((m:ℝ)+1)*log ((m:ℝ)+1) := by
  obtain ⟨hw,_,s,hs,hb⟩ := last_spec hm
  have sp : (2:ℝ)≤s := by exact_mod_cast hs
  have sm : (s:ℝ)≤m := by exact_mod_cast hb.2.1
  have q := log_per_leaf_anti (show 1≤(2:ℝ) by norm_num) (show 1≤(s:ℝ) by linarith) sp
  change log (1+(s:ℝ))/(s:ℝ) ≤ log (1+(2:ℝ))/2 at q
  norm_num1 at q
  have d := relaxed hm hs hb
  have l : log (1+(s:ℝ)) ≤ log ((m:ℝ)+1) := log_le_log (by linarith) (by linarith)
  have main := mul_le_mul_of_nonneg_left l (show 0≤(m:ℝ)+1 by positivity)
  have v := mul_lt_mul_of_pos_right (show 1/8 < log 2 - log (1+(s:ℝ))/(s:ℝ) by linarith only [q,margin]) (show 0<2*last m by linarith)
  linarith only [d,main,v]

/-- Sharp uniform upper asymptotic constant of the true terminal threshold. -/
theorem last_upper_constant {α : ℝ} (ha : 1/(2*log 2)<α) :
    ∀ᶠ m : ℕ in atTop, last m < α*((m:ℝ)+1)*log ((m:ℝ)+1) := by
  have c : 0<log 2 := log_pos (by norm_num)
  have ap : 0<α := lt_trans (by positivity) ha
  have ac : 1<2*α*log 2 := by linarith only [(div_lt_iff₀ (mul_pos two_pos c)).mp ha]
  let d := log 2-1/(2*α)
  have dp : 0<d := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (mul_pos two_pos ap)).mpr
    linarith only [ac]
  obtain ⟨K,hK⟩ := eventually_atTop.mp (logPerLeaf_zero.eventually_lt_const dp)
  let M := max K 2
  have nUp : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have logUp := Real.tendsto_log_atTop.comp nUp
  have ev := logUp.eventually_gt_atTop (4*log (1+M)/α)
  filter_upwards [eventually_ge_atTop (4:ℕ),ev] with m hm hbig
  obtain ⟨hw,_,s,hs,hb⟩ := last_spec hm
  have sp : (2:ℝ)≤s := by exact_mod_cast hs
  have sm : (s:ℝ)≤m := by exact_mod_cast hb.2.1
  have np : 0<(m:ℝ)+1 := by positivity
  have lp : 0<log ((m:ℝ)+1) := log_pos (by linarith)
  have b := relaxed hm hs hb
  by_cases hlarge : K≤(s:ℝ)
  · have z := hK (s:ℝ) hlarge
    change log (1+(s:ℝ))/(s:ℝ)<log 2-1/(2*α) at z
    have h1 : 1/(2*α)<log 2-log (1+(s:ℝ))/(s:ℝ) := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 (show 0<2*last m by linarith)
    have l : log (1+(s:ℝ)) ≤ log ((m:ℝ)+1) := log_le_log (by linarith) (by linarith)
    have p := mul_le_mul_of_nonneg_left l np.le
    have divform : (1/(2*α))*(2*last m)=last m/α := by field_simp; ring
    rw [divform] at h2
    have f := (div_lt_iff₀ ap).mp ((h2.trans_le b).trans_le p)
    linarith only [f]
  · have q := log_per_leaf_anti (show 1≤(2:ℝ) by norm_num) (show 1≤(s:ℝ) by linarith) sp
    change log (1+(s:ℝ))/(s:ℝ) ≤ log (1+(2:ℝ))/2 at q
    norm_num1 at q
    have h2 := mul_lt_mul_of_pos_right (show 1/8 < log 2-log (1+(s:ℝ))/(s:ℝ) by linarith only [q,margin])
      (show 0<2*last m by linarith)
    have l : log (1+(s:ℝ)) ≤ log (1+M) :=
      log_le_log (by linarith) (add_le_add_left ((le_of_not_ge hlarge).trans (le_max_left _ _)) 1)
    have p := mul_le_mul_of_nonneg_left l np.le
    change 4*log (1+M)/α < log ((m:ℝ)+1) at hbig
    have v := mul_lt_mul_of_pos_left ((div_lt_iff₀ ap).mp hbig) np
    linarith only [v,b,h2,p]

end HeavyJump
