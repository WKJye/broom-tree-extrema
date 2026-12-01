import MovingRoot
noncomputable section
open Real Set Filter
open scoped Topology Classical
namespace HeavyMono.First

lemma root_geo : ∀ᶠ n : ℕ in atTop,0≤rootHandle n ∧ rootHandle n+2≤n := by
  filter_upwards [root_valid,eventually_geo] with n v h using
    ⟨by linarith [v.1,h.1],by linarith [v.2.1,h.2]⟩
lemma shifted {P : ℕ→Prop} (h : ∀ᶠ n in atTop,P n) : ∀ᶠ n in atTop,P (n+1) :=
  (tendsto_add_atTop_nat 1).eventually h

lemma curved_signed {m a b : ℝ} (al : 0≤a) (bl : 0≤b) (ah : a+2≤m) (bh : b+2≤m) :
    ∃ c∈Icc (min a b) (max a b+1),delta m b 1-delta m a 1=(b-a)*Yjj m c 1 := by
  rcases le_total a b with h|h
  · simpa [min_eq_left h,max_eq_right h] using curved_mvt al bh h (le_rfl : (1:ℝ)≤1)
  obtain ⟨c,hc,eq⟩ := curved_mvt bl ah h (le_rfl : (1:ℝ)≤1)
  refine ⟨c,by simpa [min_eq_right h,max_eq_left h] using hc,?_⟩
  rw [show b-a= -(a-b) by ring,neg_mul,←eq];ring

lemma between_scale {y : ℕ→ℝ} (h : ∀ᶠ n : ℕ in atTop,
    y n ∈ Icc (min (rootHandle n) (rootHandle (n+1))) (max (rootHandle n) (rootHandle (n+1))+1)) :
    Lim (fun n : ℕ=>D (y n)*z n/n) alpha0 := by
  have lower := rootScale.min nextScale
  have upper := (rootScale.max nextScale).add (z_over_m naturalTop)
  simp only [min_self] at lower;simp only [max_self,add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper _ _
  · filter_upwards [h,naturalTop.eventually_gt_atTop 0,(ztop naturalTop).eventually_gt_atTop 0] with n b hp hq
    change min _ _ ≤ _
    rcases le_total (rootHandle n) (rootHandle (n+1)) with v|v
    · apply min_le_of_left_le; apply div_le_div_of_nonneg_right _ hp.le;apply mul_le_mul_of_nonneg_right _ hq.le
      dsimp [D];rw [min_eq_left v] at b; linarith [b.1]
    · apply min_le_of_right_le; apply div_le_div_of_nonneg_right _ hp.le;apply mul_le_mul_of_nonneg_right _ hq.le
      dsimp [D];rw [min_eq_right v] at b; linarith [b.1]
  · filter_upwards [h,naturalTop.eventually_gt_atTop 0,(ztop naturalTop).eventually_gt_atTop 0] with n b hp hq
    change _≤max _ _+_
    rcases le_total (rootHandle n) (rootHandle (n+1)) with v|v
    · apply le_trans _ (add_le_add_right (le_max_right _ _) _)
      rw [←add_div];apply div_le_div_of_nonneg_right _ hp.le
      rw [max_eq_right v] at b;dsimp [D];nlinarith only [mul_le_mul_of_nonneg_right b.2 hq.le]
    · apply le_trans _ (add_le_add_right (le_max_left _ _) _)
      rw [←add_div];apply div_le_div_of_nonneg_right _ hp.le
      rw [max_eq_left v] at b;dsimp [D];nlinarith only [mul_le_mul_of_nonneg_right b.2 hq.le]

lemma root_steps : Lim (fun n=>rootHandle (n+1)-rootHandle n) 0 := by
  obtain ⟨p,hp⟩ := eventually_choose_pair (root_geo.mono (fun n h=>parameter_mvt h.1 h.2))
  have near : ∀ᶠ n : ℕ in atTop,jinit n-2≤(p n).2 ∧ (p n).2≤jinit n+2 := by
    filter_upwards [hp,root_valid] with n h v
    exact ⟨by linarith [v.1,h.2.1.1],by linarith [v.2.1,h.2.1.2]⟩
  have pscale := (near_regime_one near).handle
  have r := mixed_scales (hp.mono (fun n h=>h.1)) pscale
  have pL := r.YjmLimit
  have rate := step_rates (hp.mono (fun n h=>h.1))
  have L1 := (pL.mul rate.2.2.1).div (rate.2.1.pow 2) (by norm_num)
  simp only [mul_one,one_pow,div_one] at L1
  let jm := fun n : ℕ => Yjm (p n).1 (p n).2 1
  have nl : Lim (fun n : ℕ=>jm n*n^2/L n) (-cc/alpha0^2-1/2) := by
    apply L1.congr'
    filter_upwards [naturalTop.eventually_gt_atTop 1,rate.1.eventually_gt_atTop 1] with n hn hm
    have l : 0<L n := log_pos hn;have o : 0<L (p n).1 := log_pos hm
    have m : 0<(p n).1 := by linarith
    have N : 0<(n:ℝ) := by linarith
    change (jm n*(p n).1^2/L (p n).1)*(L (p n).1/L n)/((p n).1/n)^2=_;field_simp [l.ne',o.ne',m.ne',N.ne'];ring
  have candidates : ∀ᶠ n : ℕ in atTop,∃ c∈Icc (min (rootHandle n) (rootHandle (n+1))) (max (rootHandle n) (rootHandle (n+1))+1),
      delta (n+1) (rootHandle (n+1)) 1-delta (n+1) (rootHandle n) 1=(rootHandle (n+1)-rootHandle n)*Yjj (n+1) c 1 := by
    filter_upwards [root_geo,shifted root_geo] with n h v
    apply curved_signed h.1 v.1 (by linarith [h.2]); exact_mod_cast v.2
  obtain ⟨c,hc⟩ := eventually_choose_pair candidates
  have mb : ∀ᶠ n : ℕ in atTop, (n:ℝ)≤(n:ℝ)+1 ∧ (n:ℝ)+1≤n+1 :=
    Eventually.of_forall fun n=>⟨by linarith,le_rfl⟩
  have rr := mixed_scales mb (between_scale (hc.mono (fun n h=>h.1)))
  have rate2 := step_rates mb
  have H := (rr.YjjScaled.mul (rate2.2.2.2.pow 3)).div (rate2.2.1.pow 2) (by norm_num)
  simp only [one_pow,mul_one,div_one] at H
  let jj := fun n : ℕ=>Yjj ((n:ℝ)+1) (c n) 1
  have den : Lim (fun n : ℕ=>jj n*(n:ℝ)^2/z n^3) (2*cc/alpha0^3) := by
    apply H.congr'
    filter_upwards [naturalTop.eventually_gt_atTop 1,(ztop naturalTop).eventually_gt_atTop 0,(ztop rate2.1).eventually_gt_atTop 0] with n h z1 z2
    change (jj n*((n:ℝ)+1)^2/z ((n:ℝ)+1)^3)*(z ((n:ℝ)+1)/z n)^3/(((n:ℝ)+1)/n)^2 = _
    have m : 0<(n:ℝ)+1 := by linarith
    have N : 0<(n:ℝ) := by linarith
    field_simp [m.ne',N.ne',z1.ne',z2.ne'];ring
  have dp : 0<2*cc/alpha0^3 := by have := alphaPos;unfold cc;positivity
  have small := (nl.div den dp.ne').neg.div_atTop (ztop naturalTop)
  apply small.congr'
  filter_upwards [hp,hc,root_valid,shifted root_valid,
    den.eventually (lt_mem_nhds dp),naturalTop.eventually_gt_atTop 1,(ztop naturalTop).eventually_gt_atTop 0] with n pp cq hv hv' d N zp
  have e := pp.2.2;have q := cq.2
  rw [hv.2.2,sub_zero] at e
  rw [show ((n:ℝ)+1) = (n+1:ℕ) by simp,hv'.2.2,show ((n+1:ℕ):ℝ)=(n:ℝ)+1 by simp,zero_sub] at q
  have eq : -jm n=(rootHandle (n+1)-rootHandle n)*jj n := by change -Yjm (p n).1 (p n).2 1=_;rw [←e];exact q
  have jp : jj n≠0 := by intro eq;rw [eq,zero_mul,zero_div] at d;exact lt_irrefl _ d
  have lp : 0<L n := log_pos N
  have zz : z n^2=L n := sq_sqrt lp.le
  have n0 : 0<(n:ℝ) := by linarith
  change -((jm n*(n:ℝ)^2/L n)/(jj n*(n:ℝ)^2/z n^3))/z n=_
  rw [←zz];field_simp [jp,zp.ne',n0.ne'];nlinarith only [congrArg (fun u:ℝ => u*((n:ℝ)^2*z n^3)) eq]
end HeavyMono.First
