import JumpStationary

noncomputable section
namespace HeavyJump
open Real Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

private lemma np (m : ℕ) : 0<nVal m := by dsimp [nVal]; positivity
lemma last_atTop : Tendsto last atTop atTop := by
  apply tendsto_atTop_mono' _ _ weight_over_n_top
  filter_upwards [eventually_ge_atTop (4:ℕ)] with m hm
  have e := (last_spec hm).1
  have n : 1≤nVal m := by simp [nVal]
  exact div_le_self (by linarith) n

lemma n_over_last_zero : Tendsto (fun m => nVal m/last m) atTop (𝓝 0) := by
  have d := tendsto_const_nhds.div_atTop weight_over_n_top (a:=1)
  simpa [one_div] using d

lemma log_last_scale : Tendsto (fun m => log (last m)/nLog m) atTop (𝓝 1) := by
  have cp : 0<1/(2*log 2) := by positivity
  have h := (Real.continuousAt_log cp.ne').tendsto.comp last_sharp
  have u := h.div_atTop nLog_top
  have v := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nLog_top
  have res := (u.add (tendsto_const_nhds (x:=(1:ℝ)))).add v
  apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using res).congr'
  filter_upwards [nLog_top.eventually_gt_atTop 0,last_atTop.eventually_gt_atTop 0] with m hl hw
  change log (last m/(nVal m*nLog m))/nLog m+1+log (nLog m)/nLog m=_
  rw [log_div hw.ne' (mul_pos (np m) hl).ne',log_mul (np m).ne' hl.ne']
  change (log (last m)-(nLog m+log (nLog m)))/nLog m+1+log (nLog m)/nLog m=_
  field_simp; ring

private lemma near_log_scale {s : ℕ → ℕ} (hs : terminalChoice s) {x : ℕ → ℝ}
    (near : ∀ᶠ m in atTop, (s m:ℝ)-3≤x m ∧ x m≤(s m:ℝ)+3) :
    Tendsto (fun m => log (x m)/nLog m) atTop (𝓝 1) := by
  have small : Tendsto (fun m => log 2/nLog m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop nLog_top
  have a := (head_log_scale hs).sub small
  have b := (head_log_scale hs).add small
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using a) (by simpa using b)
  all_goals
    filter_upwards [near,(terminal_head_atTop hs).eventually_gt_atTop 9,nLog_top.eventually_gt_atTop 0] with m hx hm hl
  · have left := log_le_log (show 0<(1+(s m:ℝ))/2 by positivity) (show (1+(s m:ℝ))/2≤x m by linarith [hx.1])
    rw [log_div (by positivity) (by norm_num)] at left
    change log (1+(s m:ℝ))/nLog m - log 2/nLog m ≤ log (x m)/nLog m
    rw [← sub_div]; exact (div_le_div_iff_of_pos_right hl).mpr left
  · have right := log_le_log (show 0<x m by linarith [hx.1]) (show x m≤(1+(s m:ℝ))*2 by linarith [hx.2])
    rw [log_mul (by positivity) (by norm_num)] at right
    change log (x m)/nLog m ≤ log (1+(s m:ℝ))/nLog m + log 2/nLog m
    rw [← add_div]; exact (div_le_div_iff_of_pos_right hl).mpr right

private lemma critical_choice {s : ℕ → ℕ} (hs : terminalChoice s) :
    ∃ x : ℕ → ℝ, ∀ᶠ m in atTop, (s m:ℝ)-1<x m ∧ x m<(s m:ℝ)+1 ∧ slopeLog (last m) (x m)=0 := by
  classical
  let P := fun (m : ℕ) (x : ℝ) => (s m:ℝ)-1<x ∧ x<(s m:ℝ)+1 ∧ slopeLog (last m) x=0
  refine ⟨fun m => if h : ∃ z, P m z then Classical.choose h else 3,?_⟩
  filter_upwards [hs,(terminal_head_atTop hs).eventually_gt_atTop 4,
    (head_sublinear hs).eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    eventually_ge_atTop (4:ℕ)] with m hb h4 hn hm
  have sp : (4:ℝ)<s m := h4
  have s0 : 3≤s m := by exact_mod_cast (show (3:ℝ)≤s m by linarith)
  have sm : s m+1≤m := by
    have d := (div_lt_iff₀ (np m)).mp hn
    dsimp [nVal] at d
    have m0 : (4:ℝ)≤m := by exact_mod_cast hm
    exact_mod_cast (show (s m:ℝ)+1≤(m:ℝ) by linarith)
  have e : ∃ x, P m x := stationary_neighbor hm s0 sm hb.2
  rw [dif_pos e]
  exact Classical.choose_spec e

private lemma critical_estimates {s : ℕ → ℕ} (hs : terminalChoice s) {x : ℕ → ℝ}
    (crit : ∀ᶠ m in atTop, (s m:ℝ)-1<x m ∧ x m<(s m:ℝ)+1 ∧ slopeLog (last m) (x m)=0) :
    Tendsto (fun m => last m*(HeavyMono.aa (x m)/HeavyMono.a (x m))) atTop (𝓝 (1/2)) := by
  have near := crit.mono fun m h => (show (s m:ℝ)-3≤x m ∧ x m≤(s m:ℝ)+3 by constructor <;> linarith [h.1,h.2.1])
  have near1 := crit.mono fun m h => (show (s m:ℝ)-3≤x m-1 ∧ x m-1≤(s m:ℝ)+3 by constructor <;> linarith [h.1,h.2.1])
  have lx := near_log_scale hs near
  have lxm := near_log_scale hs (x:=fun m => x m-1) near1
  have xpos : ∀ᶠ m in atTop, 2<x m :=
    (crit.and ((terminal_head_atTop hs).eventually_gt_atTop 4)).mono (fun m h => by linarith [h.1.1,h.2])
  have hxzero : Tendsto (fun m => last m/(x m*(x m-1))) atTop (𝓝 0) := by
    have q := (lx.add lxm).sub log_last_scale
    have a : Tendsto (fun m => log (x m*(x m-1)/last m)/nLog m) atTop (𝓝 1) := by
      apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using q).congr'
      filter_upwards [xpos,last_atTop.eventually_gt_atTop 0] with m hx hw
      rw [log_div (mul_pos (by linarith) (by linarith)).ne' hw.ne',log_mul (by linarith) (by linarith)]
      ring
    have lg := a.pos_mul_atTop zero_lt_one nLog_top
    have e : Tendsto (fun m => log (x m*(x m-1)/last m)) atTop atTop := by
      apply lg.congr'
      filter_upwards [nLog_top.eventually_gt_atTop 0] with m hl
      exact div_mul_cancel₀ _ hl.ne'
    have inv := tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp e) (a:=1)
    apply inv.congr'
    filter_upwards [xpos,last_atTop.eventually_gt_atTop 0] with m hx hw
    change 1/exp (log (x m*(x m-1)/last m))=_
    rw [exp_log (div_pos (mul_pos (by linarith) (by linarith)) hw)]
    simp
  have xzero : Tendsto (fun m => x m/last m) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds n_over_last_zero
    · filter_upwards [xpos,last_atTop.eventually_gt_atTop 0] with m hx hw using div_nonneg (by linarith) hw.le
    · filter_upwards [hs,crit,last_atTop.eventually_gt_atTop 0] with m v h hw
      have sm : (s m:ℝ)≤m := by exact_mod_cast v.2.2.1
      exact (div_le_div_iff_of_pos_right hw).mpr (show x m≤nVal m by dsimp [nVal]; linarith [h.2.1])
  have z1 : Tendsto (fun m => 1/(2+x m/last m)) atTop (𝓝 (1/2)) := by
    simpa only [Pi.div_apply,add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).div ((tendsto_const_nhds (x:=(2:ℝ))).add xzero) (by norm_num)
  have eTop := tendsto_atTop_add_const_right _ 1 (Real.tendsto_log_atTop.comp last_atTop)
  have dz : Tendsto (fun m => 1/(1+log (last m))) atTop (𝓝 0) := by
    simpa only [add_comm,Function.comp_def] using (tendsto_const_nhds.div_atTop eTop (a:=1))
  have z2 : Tendsto (fun m => last m*((1+log (last m+x m))/H (x m) (last m)-1/x m)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds dz
    all_goals filter_upwards [xpos,last_atTop.eventually_gt_atTop 1] with m hx hw
    · exact mul_nonneg (by linarith) (entropy_derivative_bounds hw.le (by linarith)).1
    · have e := mul_le_mul_of_nonneg_left (entropy_derivative_bounds hw.le (show 1≤x m by linarith)).2 (show 0≤last m by linarith)
      have h0 : last m ≠ 0 := by linarith
      have g0 : 1+log (last m) ≠ 0 := by linarith [log_nonneg hw.le]
      convert e using 1 <;> field_simp <;> ring
  have z := (z1.add hxzero).sub z2
  rw [add_zero,sub_zero] at z
  apply z.congr'
  filter_upwards [crit,xpos,last_atTop.eventually_gt_atTop 1] with m hc hx hw
  have h := hc.2.2
  dsimp [slopeLog] at h
  have ax : x m≠0 := by linarith
  have bx : x m-1 ≠ 0 := by linarith
  have ww : last m ≠ 0 := by linarith
  have q : 2*last m+x m ≠ 0 := by linarith
  have a : 1/(2+x m/last m) = last m*(1/(2*last m+x m)) := by field_simp
  have b : last m/(x m*(x m-1))=last m*(1/(x m-1)-1/x m) := by field_simp <;> ring_nf <;> simp
  rw [a,b]
  linarith only [congrArg (fun z : ℝ => last m*z) h]

/-- Any terminal competitor has s ∼ n/log n ordinary head leaves. -/
theorem last_head_sharp {s : ℕ → ℕ} (hs : terminalChoice s) :
    Tendsto (fun m => (s m:ℝ)*nLog m/nVal m) atTop (𝓝 1) := by
  obtain ⟨x,crit⟩ := critical_choice hs
  have e := critical_estimates hs crit
  have near := crit.mono fun m h => (show (s m:ℝ)-3≤1+x m ∧ 1+x m≤(s m:ℝ)+3 by constructor <;> linarith [h.1,h.2.1])
  have lx := near_log_scale hs (x:=fun m => 1+x m) near
  have xt : Tendsto x atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [crit,(terminal_head_atTop hs).eventually_ge_atTop (b+2)] with m h s1
    linarith [h.1]
  have x1t : Tendsto (fun m => 1+x m) atTop atTop := by
    simpa only [add_comm] using tendsto_atTop_add_const_right _ 1 xt
  have ax : Tendsto (fun m => HeavyMono.a (x m)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp x1t) (a:=log 2)
    simpa only [HeavyMono.a,Function.comp_def,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub h
  let K := fun m => (last m*(HeavyMono.aa (x m)/HeavyMono.a (x m)))*HeavyMono.a (x m)*
      (log (1+x m)/nLog m)^2
  have k : Tendsto K atTop (𝓝 (1/2)) := by simpa [K] using (e.mul ax).mul (lx.pow 2)
  have p := (last_sharp.const_mul (log 2)).div k (by norm_num)
  have cp := (log_pos (show (1:ℝ)<2 by norm_num)).ne'
  have eq : log 2*(1/(2*log 2))/(1/2)=1 := by field_simp <;> ring
  rw [eq] at p
  have lim : Tendsto (fun m => (1+x m)*nLog m/nVal m) atTop (𝓝 1) := by
    apply p.congr'
    filter_upwards [xt.eventually_gt_atTop 2,last_atTop.eventually_gt_atTop 0,
      nLog_top.eventually_gt_atTop 0] with m hx hw hl
    have a : 0<HeavyMono.a (x m) := by
      unfold HeavyMono.a; apply sub_pos.mpr; apply (div_lt_one (log_pos (by linarith))).mpr
      exact log_lt_log (by norm_num) (by linarith)
    have lg : 0<log (1+x m) := log_pos (by linarith)
    have xx : 0<1+x m := by linarith
    have aa : 0<HeavyMono.aa (x m) := div_pos (log_pos (by norm_num)) (mul_pos xx (sq_pos_of_pos lg))
    have kp : 0<K m := by dsimp [K]; positivity
    change log 2*(last m/(nVal m*nLog m))/K m=(1+x m)*nLog m/nVal m
    rw [div_eq_iff kp.ne']
    dsimp only [K,HeavyMono.aa]
    field_simp [(np m).ne',hl.ne',a.ne',lg.ne',xx.ne'] <;> ring
  have r : Tendsto (fun m => nLog m/nVal m) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp nVal_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using lim.sub (r.const_mul 2)) lim
  all_goals
    filter_upwards [crit,nLog_top.eventually_gt_atTop 0] with m h hl
    have k := div_pos hl (np m)
  · change (1+x m)*nLog m/nVal m-2*(nLog m/nVal m) ≤ (s m:ℝ)*nLog m/nVal m
    simp only [mul_div_assoc,← sub_mul]
    apply mul_le_mul_of_nonneg_right _ k.le
    linarith only [h.2.1]
  · change (s m:ℝ)*nLog m/nVal m ≤ (1+x m)*nLog m/nVal m
    simp only [mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ k.le
    linarith only [h.1]

end HeavyJump
