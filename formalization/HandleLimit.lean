import HandleBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Real Set Filter
open scoped Topology
namespace HeavyMono.First

lemma ztop {m : ℕ→ℝ} (hm : Tendsto m atTop atTop) : Tendsto (fun n => z (m n)) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [(tendsto_log_atTop.comp hm).eventually_ge_atTop ((max b 1)^2)] with i hi
  have hb : 0≤max b 1 := by linarith [le_max_right b 1]
  change (max b 1)^2 ≤ L (m i) at hi
  exact (le_max_left b 1).trans ((le_sqrt hb (by linarith [sq_nonneg (max b 1)])).mpr hi)
lemma z_over_m {m : ℕ→ℝ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => z (m n)/m n) atTop (𝓝 0) := by
  have loglim := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm
  apply squeeze_zero' _ _ loglim
  · filter_upwards [hm.eventually_gt_atTop 0] with n hn; exact div_nonneg (sqrt_nonneg _) hn.le
  filter_upwards [hm.eventually_gt_atTop 0,(ztop hm).eventually_ge_atTop 1] with n hn hz
  apply div_le_div_of_nonneg_right _ hn.le
  have h0 : 0≤L (m n) := by
    by_contra! h; have := sqrt_eq_zero_of_nonpos h.le; change 1≤sqrt (L (m n)) at hz; linarith
  have hh := sq_sqrt h0
  change z (m n)≤L (m n)
  change z (m n)^2=L (m n) at hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sqrt_nonneg (L (m n)))]
lemma Aq_lim {m w : ℕ→ℝ} {v : ℝ} (hm : Tendsto m atTop atTop)
    (hw : Tendsto (fun i => w i/m i) atTop (𝓝 v)) :
    Tendsto (fun i => A (m i)) atTop (𝓝 cc) ∧
    Tendsto (fun i => Q (m i) (w i)) atTop (𝓝 (1+v)) := by
  have z0 : Tendsto (fun n => L (m n)/m n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm
  refine ⟨by simpa [A] using (tendsto_const_nhds (x:=cc)).sub z0, ?_⟩
  apply ((tendsto_const_nhds (x:=(1:ℝ))).add hw).congr'
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  dsimp [Q]; field_simp; ring

lemma B_lim {m w t : ℕ→ℝ} {v α : ℝ} (hm : Tendsto m atTop atTop)
    (hw : Tendsto (fun i => w i/m i) atTop (𝓝 v)) (hv : 0≤v) (ha : 0<α)
    (hs : ∀ᶠ i in atTop, 1≤t i) (hx : Tendsto (fun i => X (m i) (t i)) atTop (𝓝 α))
    (ha2 : α^2=2*(1+v)*cc) :
    Tendsto (fun i => B (m i) (t i) (w i)) atTop (𝓝 (2*α)) := by
  let q := 1+v
  have hq : 0<q := by dsimp [q];linarith
  have Qlim : Tendsto (fun i => Q (m i) (w i)) atTop (𝓝 q) := (Aq_lim hm hw).2
  have Ltop : Tendsto (fun i => L (m i)) atTop atTop := tendsto_log_atTop.comp hm
  have Ztop := ztop hm
  have Mpos := hm.eventually_gt_atTop 0
  have Zpos := Ztop.eventually_gt_atTop 0
  have Lpos := Ltop.eventually_gt_atTop 0
  have invm := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hm
  have jfrac : Tendsto (fun i => j (m i) (t i)/m i) atTop (𝓝 0) := by
    have lim := (hx.div_atTop Ztop).sub invm
    rw [sub_zero] at lim
    apply lim.congr'
    filter_upwards [Mpos,Zpos] with i m0 z0
    dsimp [X]; field_simp; ring
  have sM : Tendsto (fun i => (1+t i)/m i) atTop (𝓝 1) := by
    have lim := (invm.add (tendsto_const_nhds (x:=(1:ℝ)))).sub jfrac
    norm_num at lim
    apply lim.congr'
    filter_upwards [Mpos] with i m0
    dsimp [j]; field_simp; ring
  have logSM := sM.log (by norm_num)
  simp only [log_one] at logSM
  have Kl : Tendsto (fun i => K (m i) (w i)) atTop (𝓝 (1+log q)) := tendsto_const_nhds.add (Qlim.log hq.ne')
  have ratio : Tendsto (fun i => (L (m i)+K (m i) (w i))/log (1+t i)) atTop (𝓝 1) := by
    have num := (tendsto_const_nhds (x:=(1:ℝ))).add (Kl.div_atTop Ltop)
    have den := (tendsto_const_nhds (x:=(1:ℝ))).add (logSM.div_atTop Ltop)
    simp only [add_zero] at num den
    have quot := num.div den (by norm_num)
    simp only [div_one] at quot
    apply quot.congr'
    filter_upwards [Mpos,Lpos,hs] with i m0 l0 st
    have ls := log_pos (show 1<1+t i by linarith)
    change (1+K (m i) (w i)/L (m i))/(1+log ((1+t i)/m i)/L (m i)) = _
    rw [log_div (by linarith : 1+t i≠0) m0.ne']
    change (1+K (m i) (w i)/log (m i))/(1+(log (1+t i)-log (m i))/log (m i)) = _
    have ln0 : log (m i)≠0 := l0.ne'
    rw [show 1+(log (1+t i)-log (m i))/log (m i) = log (1+t i)/log (m i) by field_simp]
    dsimp [L]; field_simp
  have blim : Tendsto (fun i => b (m i) (t i) (w i)) atTop (𝓝 q) := by
    have lim := Qlim.sub (jfrac.div_const 2)
    norm_num at lim
    apply lim.congr
    intro i; dsimp [b]; ring
  have ulim : Tendsto (fun i => U (m i) (t i) (w i)) atTop
      (𝓝 ((cc/α+α/(2*q))/q)) := by
    have lim := (((Kl.div_atTop Ztop).add ((tendsto_const_nhds (x:=cc)).mul ratio |>.div hx ha.ne')).add
      (hx.div ((tendsto_const_nhds (x:=(2:ℝ))).mul Qlim) (by positivity))).div blim hq.ne'
    simpa only [zero_add,mul_one,U] using lim
  have rem : Tendsto (fun i => z (m i)/(2*Q (m i) (w i)*m i)) atTop (𝓝 0) := by
    have lim := (z_over_m hm).div ((tendsto_const_nhds (x:=(2:ℝ))).mul Qlim) (by positivity)
    simp only [zero_div] at lim
    exact lim.congr (fun _ => by dsimp; ring)
  have lim := ((tendsto_const_nhds (x:=(2:ℝ))).mul Qlim).mul
    (((Qlim.mul ulim).add ((tendsto_const_nhds (x:=cc)).div_atTop Ztop)).add rem)
  have lim2 : 2*q*(q*((cc/α+α/(2*q))/q)+0+0)=2*α := by
    have ec : cc=α^2/(2*q) := (eq_div_iff (by positivity)).mpr (by dsimp [q]; linarith only [ha2, mul_comm (2*(1+v)) cc])
    rw [ec]; field_simp; ring
  simpa only [lim2,B] using lim

lemma squeeze_optimizer {x a b : ℕ→ℝ} {α : ℝ} (ha : 0<α)
    (hb : Tendsto b atTop (𝓝 (2*α))) (hA : Tendsto a atTop (𝓝 (α^2)))
    (dom : ∀ᶠ n in atTop, 0<x n ∧ x n^2+a n≤b n*x n) :
    Tendsto x atTop (𝓝 α) := by
  have aPos := hA.eventually (lt_mem_nhds (sq_pos_of_pos ha))
  have err : Tendsto (fun n => |b n-2*α| * b n + |α^2-a n|) atTop (𝓝 0) := by
    have h := ((hb.sub (tendsto_const_nhds (x:=2*α))).abs.mul hb).add
      (((tendsto_const_nhds (x:=α^2)).sub hA).abs)
    simpa using h
  have sq0 : Tendsto (fun n => (x n-α)^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun n => sq_nonneg _) _ err
    filter_upwards [dom,aPos] with n h hpos
    have upper : x n≤b n := by
      by_contra! hh
      nlinarith only [h.2,hpos,mul_pos (sub_pos.mpr hh) h.1]
    have hB := mul_le_mul_of_nonneg_right (le_abs_self (b n-2*α)) h.1.le
    have h' := mul_le_mul_of_nonneg_left upper (abs_nonneg (b n-2*α))
    nlinarith only [hB,h',h.2,le_abs_self (α^2-a n)]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa [Function.comp_def,dist_eq,sqrt_sq_eq_abs] using (continuous_sqrt.tendsto (0:ℝ)).comp sq0
end HeavyMono.First
