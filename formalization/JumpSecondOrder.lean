import JumpExpansion

noncomputable section
namespace HeavyJump
open Real Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

private lemma np (m : ℕ) : 0<nVal m := by dsimp [nVal]; positivity
def headPick (m : ℕ) := if h : 4≤m then Classical.choose (last_spec h).2.2 else 2

theorem canonical_choice : terminalChoice headPick := by
  filter_upwards [eventually_ge_atTop (4:ℕ)] with m hm
  rw [headPick,dif_pos hm]
  exact Classical.choose_spec (last_spec hm).2.2

private def R (s : ℕ → ℕ) (m : ℕ) := E m (last m)/E (s m) (last m)
private def eta (s : ℕ → ℕ) (m : ℕ) := (1-1/(s m:ℝ))*R s m
private def du (s : ℕ → ℕ) (m : ℕ) := (nVal m-(s m:ℝ))/(2*last m+nVal m)
private def lh (s : ℕ → ℕ) (m : ℕ) := log (1+(s m:ℝ))

private lemma ordinary_fraction : Tendsto (fun m:ℕ => (m:ℝ)/nVal m) atTop (𝓝 1) := by
  have z := tendsto_const_nhds.div_atTop nVal_top (a:=(1:ℝ))
  apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub z).congr
  intro m
  change 1-(nVal m)⁻¹=(m:ℝ)/nVal m
  field_simp [(np m).ne']
  dsimp [nVal]; ring

private lemma ratio_expansion {s : ℕ → ℕ} (hs : terminalChoice s) :
    Tendsto (fun m => (R s m-1)*(nLog m)^2) atTop (𝓝 (log 2)) := by
  have hl := average_correction (j:=fun m : ℕ => (m:ℝ))
    ((eventually_ge_atTop (4:ℕ)).mono fun m h => ⟨by dsimp; exact_mod_cast (show 1≤m by omega),by dsimp [nVal];linarith⟩)
    ordinary_fraction
  have hs' := average_correction (j:=fun m => (s m:ℝ)) (hs.mono fun m h => ⟨
    by dsimp; exact_mod_cast (show 1≤s m by omega), by
      have : (s m:ℝ)≤m := by exact_mod_cast h.2.2.1
      dsimp [nVal]; linarith⟩) (head_sublinear hs)
  have hs0 : Tendsto (fun m => (E (s m) (last m)-(1+log (last m)))/nLog m) atTop (𝓝 0) := by
    have e := hs'.div_atTop (by exact (tendsto_pow_atTop (show (2:ℕ)≠0 by decide)).comp nLog_top :
      Tendsto (fun m => (nLog m)^2) atTop atTop)
    apply e.congr'
    filter_upwards [nLog_top.eventually_gt_atTop 0] with m hm
    field_simp [hm.ne'] <;> ring
  have g : Tendsto (fun m => (1+log (last m))/nLog m) atTop (𝓝 1) := by
    have d := (tendsto_const_nhds.div_atTop nLog_top (a:=(1:ℝ))).add log_last_scale
    simpa only [zero_add,add_div] using d
  have en : Tendsto (fun m => E (s m) (last m)/nLog m) atTop (𝓝 1) := by
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using hs0.add g).congr
    intro m; ring
  have e := (hl.sub hs').div en (by norm_num)
  apply (show Tendsto _ _ (𝓝 (log 2)) by simpa using e).congr'
  filter_upwards [hs,last_atTop.eventually_gt_atTop 1,nLog_top.eventually_gt_atTop 0] with m h hw hL
  have sp : (2:ℝ)≤s m := by exact_mod_cast h.1
  have gp : 0<1+log (last m) := by linarith [log_nonneg hw.le]
  have ep := gp.trans_le (entropy_average_bounds (s:=(s m:ℝ)) (by linarith) hw.le).1
  dsimp [R]
  field_simp [ep.ne',hL.ne'] <;> ring

private lemma eta_expansion {s : ℕ → ℕ} (hs : terminalChoice s) :
    Tendsto (fun m => (eta s m-1)*(nLog m)^2) atTop (𝓝 (log 2)) := by
  have rat := ratio_expansion hs
  have r0 : Tendsto (R s) atTop (𝓝 1) := by
    have t := rat.div_atTop ((tendsto_pow_atTop (show (2:ℕ)≠0 by decide)).comp nLog_top)
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using t.add (tendsto_const_nhds (x:=(1:ℝ)))).congr'
    filter_upwards [nLog_top.eventually_gt_atTop 0] with m hm
    change (R s m-1)*nLog m^2/nLog m^2+1=R s m
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hm.ne')]; ring
  have z : Tendsto (fun m => (nLog m)^2/(s m:ℝ)) atTop (𝓝 0) := by
    have t : Tendsto (fun m => (nLog m)^3/nVal m) atTop (𝓝 0) := by
      simpa [nLog,Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp nVal_top
    apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa using t.div (last_head_sharp hs) one_ne_zero).congr'
    filter_upwards [hs,nLog_top.eventually_gt_atTop 0] with m h hm
    have sp : (2:ℝ)≤s m := by exact_mod_cast h.1
    have sn : (s m:ℝ)≠0 := by linarith
    change nLog m^3/nVal m/((s m:ℝ)*nLog m/nVal m)=_
    field_simp [sn,(np m).ne',hm.ne'] <;> ring
  apply (show Tendsto _ _ (𝓝 (log 2)) by simpa using rat.sub (r0.mul z)).congr
  intro m; dsimp [eta]; ring

private lemma dScale {s : ℕ → ℕ} (hs : terminalChoice s) :
    Tendsto (fun m => du s m*nLog m) atTop (𝓝 (log 2)) := by
  have c : 0<log 2 := log_pos (by norm_num)
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub (head_sublinear hs)).div
    ((last_sharp.const_mul 2).add (tendsto_const_nhds.div_atTop nLog_top (a:=(1:ℝ))))
    (by positivity)
  have i : (1-0)/(2*(1/(2*log 2))+0)=log 2 := by field_simp [c.ne']
  rw [i] at lim
  apply lim.congr'
  filter_upwards [last_atTop.eventually_gt_atTop 1,nLog_top.eventually_gt_atTop 0] with m hw hL
  change (1-(s m:ℝ)/nVal m)/(2*(last m/(nVal m*nLog m))+1/nLog m)=_
  have den : 0<2*(last m/(nVal m*nLog m))+1/nLog m := by have := np m; positivity
  have d : 0<2*last m+nVal m := by linarith [np m]
  have num : 1-(s m:ℝ)/nVal m=(nVal m-(s m:ℝ))/nVal m := by field_simp [(np m).ne']
  have denom : 2*(last m/(nVal m*nLog m))+1/nLog m=(2*last m+nVal m)/(nVal m*nLog m) := by
    field_simp [(np m).ne',hL.ne']; ring
  rw [num,denom,div_div_eq_mul_div]
  dsimp only [du]
  field_simp [(np m).ne',hL.ne',d.ne'] <;> ring

private lemma identity_at_terminal {m : ℕ} {s : ℕ → ℕ} (hm : 4≤m) (hs : 2≤s m)
    (hb : wins m (s m) (last m)) :
    1-log 2/lh s m=(1-du s m)*eta s m := by
  obtain ⟨hw,hc,_⟩ := last_spec hm
  have e := terminal_eq_challenger hw hc hs hb
  have sn : (2:ℝ)≤s m := by exact_mod_cast hs
  have mn : (4:ℝ)≤m := by exact_mod_cast hm
  have sp : 0<(s m:ℝ) := by linarith
  have mp : 0<(m:ℝ) := by linarith
  have ln : 0<lh s m := log_pos (by linarith)
  have gc : 0<1+log (last m) := by linarith [log_nonneg hw]
  have es := gc.trans_le (entropy_average_bounds (s:=(s m:ℝ)) (by linarith) hw).1
  have hpos : 0 < H (s m) (last m) := HeavyMono.h_pos (x:=(s m:ℝ)) hw (by linarith)
  have d1 : 0<((s m:ℝ)-1)*(last m+(s m:ℝ)/2) := mul_pos (by linarith) (by linarith)
  have d2 : 0<(m:ℝ)*(last m+nVal m/2) := mul_pos mp (by have := np m; positivity)
  have den : 2*last m+nVal m ≠ 0 := by linarith [np m]
  change ((1-log 2/lh s m)*H (s m) (last m))/(((s m:ℝ)-1)*(last m+(s m:ℝ)/2)) = _ at e
  have cform : C ((m:ℝ)+1) (last m)=H m (last m)/((m:ℝ)*(last m+nVal m/2)) := by simp [C,nVal]
  rw [cform,div_eq_div_iff d1.ne' d2.ne'] at e
  let a := 1-log 2/lh s m
  change a = (1-du s m)*eta s m
  have hS : H (s m) (last m) ≠ 0 := hpos.ne'
  have frac : (1-du s m)*eta s m =
      H m (last m)*(((s m:ℝ)-1)*(last m+(s m:ℝ)/2)) /
      (H (s m) (last m)*((m:ℝ)*(last m+nVal m/2))) := by
    have wn : 0<last m+nVal m/2 := by linarith [np m]
    have wd : 1-du s m=(last m+(s m:ℝ)/2)/(last m+nVal m/2) := by
      dsimp [du]
      rw [one_sub_div den,div_eq_div_iff den wn.ne']
      ring
    have es' : eta s m=((s m:ℝ)-1)*H m (last m)/((m:ℝ)*H (s m) (last m)) := by
      dsimp only [eta,R,E]
      rw [div_div_eq_mul_div]
      field_simp [sp.ne',mp.ne',hS] <;> ring
    rw [wd,es']
    field_simp [wn.ne',mp.ne',hS] <;> ring
  rw [frac,eq_div_iff (mul_pos hpos d2).ne']
  change (1-log 2/lh s m)*_ = _
  linarith only [e]

/-- Second-order terminal threshold, including the constant in the parenthesis. -/
theorem last_second_order :
    Tendsto (fun m : ℕ => 2*log 2*last m/nVal m -
      (nLog m-log (nLog m)-2-log 2)) atTop (𝓝 0) := by
  let s := headPick
  let c := log 2
  have cp : 0<c := log_pos (by norm_num)
  have hs : terminalChoice s := canonical_choice
  have u := eta_expansion hs
  have d := dScale hs
  have l := head_log_scale hs
  have v := last_head_sharp hs
  have invL := tendsto_const_nhds.div_atTop nLog_top (a:=c)
  have eta1 : Tendsto (eta s) atTop (𝓝 1) := by
    have t := u.div_atTop ((tendsto_pow_atTop (show (2:ℕ)≠0 by decide)).comp nLog_top)
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using t.add (tendsto_const_nhds (x:=(1:ℝ)))).congr'
    filter_upwards [nLog_top.eventually_gt_atTop 0] with m hm
    change (eta s m-1)*nLog m^2/nLog m^2+1=eta s m
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hm.ne')]; ring
  have ds : ∀ᶠ m : ℕ in atTop, 0 < du s m := by
    filter_upwards [d.eventually (lt_mem_nhds cp),nLog_top.eventually_gt_atTop 0] with m de hl
    exact pos_of_mul_pos_left de hl.le
  have e1 : Tendsto (fun m => c/du s m-lh s m) atTop (𝓝 (-1)) := by
    have lim := (((l.sub invL).mul u).neg).div (eta1.mul d) (mul_pos zero_lt_one cp).ne'
    have cv : -((1-0)*log 2)/(1*log 2) = -1 := by field_simp [cp.ne']
    rw [cv] at lim
    apply lim.congr'
    filter_upwards [hs,eta1.eventually (lt_mem_nhds zero_lt_one),ds,
      nLog_top.eventually_gt_atTop 0,eventually_ge_atTop (4:ℕ)] with m hb he hd hL hm
    have lp : 0<lh s m := by
      have sp : (2:ℝ)≤s m := by exact_mod_cast hb.1
      exact log_pos (by linarith)
    have defn := identity_at_terminal hm hb.1 hb.2
    change 1-c/lh s m=(1-du s m)*eta s m at defn
    have eq : (c-lh s m*du s m)*eta s m = -(lh s m-c)*(eta s m-1) := by
      have h := congrArg (fun z : ℝ => z*lh s m) defn
      have zz : (1-c/lh s m)*lh s m=lh s m-c := by field_simp
      dsimp only at h
      rw [zz] at h
      linarith only [h]
    change -((lh s m/nLog m-c/nLog m)*((eta s m-1)*(nLog m)^2)) /
      (eta s m*(du s m*nLog m)) = c/du s m-lh s m
    have rhs : c/du s m-lh s m = (c-lh s m*du s m)/du s m := by field_simp; ring
    rw [rhs,div_eq_div_iff (mul_pos he (mul_pos hd hL)).ne' hd.ne']
    have aa : -((lh s m/nLog m-c/nLog m)*((eta s m-1)*nLog m^2))*du s m =
        (-(lh s m-c)*(eta s m-1))*(du s m*nLog m) := by field_simp; ring
    rw [aa,← eq]
    ring
  have divone : Tendsto (fun m => c/(du s m*nLog m)) atTop (𝓝 1) := by
    simpa [c,cp.ne'] using (tendsto_const_nhds (x:=c)).div d cp.ne'
  have e2 : Tendsto (fun m => c*(2*last m+nVal m)/nVal m-lh s m) atTop (𝓝 (-2)) := by
    have lim := e1.sub (v.mul divone)
    rw [show (-1:ℝ)-1*1=-2 by norm_num] at lim
    apply lim.congr'
    filter_upwards [ds,nLog_top.eventually_gt_atTop 0,last_atTop.eventually_gt_atTop 1] with m hd hL hw
    have ns : nVal m-(s m:ℝ) ≠ 0 := by
      intro e; dsimp [du] at hd; rw [e,zero_div] at hd; exact lt_irrefl _ hd
    have den : 2*last m+nVal m ≠ 0 := by linarith [np m]
    change c/du s m-lh s m-((s m:ℝ)*nLog m/nVal m)*(c/(du s m*nLog m)) = _
    dsimp [du]
    field_simp [(np m).ne',hL.ne',ns,den] <;> ring_nf <;> try simp
  have e3 : Tendsto (fun m => lh s m-nLog m+log (nLog m)) atTop (𝓝 0) := by
    have z := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nVal_top
    have r : Tendsto (fun m => (1+(s m:ℝ))*nLog m/nVal m) atTop (𝓝 1) := by
      apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using v.add z).congr
      intro m
      change (s m:ℝ)*nLog m/nVal m+nLog m/nVal m=_
      ring
    have lim := (Real.continuousAt_log (show (1:ℝ)≠0 by norm_num)).tendsto.comp r
    rw [log_one] at lim
    apply lim.congr'
    filter_upwards [nLog_top.eventually_gt_atTop 0] with m hL
    change log ((1+(s m:ℝ))*nLog m/nVal m)=_
    rw [log_div (mul_pos (by positivity) hL).ne' (np m).ne',log_mul (by positivity) hL.ne']
    change lh s m+log (nLog m)-nLog m=_
    ring
  have comb := (e2.add e3).add (tendsto_const_nhds (x:=(2:ℝ)))
  rw [show (-2:ℝ)+0+2=0 by norm_num] at comb
  apply comb.congr
  intro m
  change c*(2*last m+nVal m)/nVal m-lh s m+(lh s m-nLog m+log (nLog m))+2=_
  dsimp [c]
  field_simp [(np m).ne']; ring

end HeavyJump
