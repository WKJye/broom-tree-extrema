import HandleJets

noncomputable section
open Real Set Filter
open scoped Topology
namespace HeavyMono.First

abbrev Lim (u : ℕ→ℝ) (a : ℝ) := Tendsto u atTop (𝓝 a)
structure Regime (m y w : ℕ→ℝ) (α : ℝ) : Prop where
  mt : Tendsto m atTop atTop
  ap : 0<α
  handle : Lim (fun i => D (y i)*z (m i)/m i) α
  valid : ∀ᶠ i in atTop, 0≤y i ∧ 1≤S (m i) (y i) ∧ 1≤w i
  small : ∃ k>0,∀ᶠ i in atTop,w i≤k*z (m i)

section
variable {m y w : ℕ→ℝ} {α : ℝ} (r : Regime m y w α)
include r
local notation "s_" => (fun i => S (m i) (y i))
local notation "z_" => (fun i => z (m i))
local notation "l_" => (fun i => L (m i))
local notation "j_" => (fun i => D (y i))

lemma Regime.logtop : Tendsto l_ atTop atTop := tendsto_log_atTop.comp r.mt
lemma Regime.invm : Lim (fun i => 1/m i) 0 := tendsto_const_nhds.div_atTop r.mt
lemma Regime.invL : Lim (fun i => 1/l_ i) 0 := tendsto_const_nhds.div_atTop r.logtop
lemma Regime.invz : Lim (fun i => 1/z_ i) 0 := tendsto_const_nhds.div_atTop (ztop r.mt)
lemma Regime.JM : Lim (fun i => j_ i/m i) 0 := by
  apply (r.handle.div_atTop (ztop r.mt)).congr'
  filter_upwards [r.mt.eventually_gt_atTop 0,(ztop r.mt).eventually_gt_atTop 0] with i m0 z0
  change (D (y i)*z (m i)/m i)/z (m i)=D (y i)/m i; field_simp; ring
lemma Regime.yM : Lim (fun i => y i/m i) 0 := by
  simpa only [sub_zero] using (r.JM.sub r.invm).congr (fun i => by dsimp [D];ring)
lemma Regime.sM : Lim (fun i => s_ i/m i) 1 := by
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub r.yM
  rw [sub_zero] at lim
  apply lim.congr'; filter_upwards [r.mt.eventually_gt_atTop 0] with i h
  dsimp [S];field_simp
lemma Regime.wM : Lim (fun i => w i/m i) 0 := by
  obtain ⟨k,hk,cap⟩ := r.small
  have lim := (z_over_m r.mt).const_mul k
  simp only [mul_zero] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [r.valid,r.mt.eventually_gt_atTop 0] with i v h using div_nonneg (by linarith [v.2.2]) h.le
  filter_upwards [cap,r.mt.eventually_gt_atTop 0] with i hi hm
  exact (div_le_div_of_nonneg_right hi hm.le).trans_eq (by ring)
lemma Regime.logwL : Lim (fun i => log (w i)/l_ i) 0 := by
  obtain ⟨k,hk,cap⟩ := r.small
  have lim := r.invz.const_mul k
  simp only [mul_zero] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [r.valid,r.logtop.eventually_gt_atTop 0] with i v h using div_nonneg (log_nonneg v.2.2) h.le
  filter_upwards [cap,r.valid,r.logtop.eventually_gt_atTop 0] with i hi v h
  have h0 := log_le_sub_one_of_pos (show 0<w i by linarith [v.2.2])
  have eq : z (m i)^2=L (m i) := sq_sqrt h.le
  have hzp : 0<z (m i) := sqrt_pos.mpr h
  calc
    log (w i)/l_ i ≤ k*z (m i)/l_ i := div_le_div_of_nonneg_right (by linarith) h.le
    _ = _ := by change k*z (m i)/L (m i)=k*(1/z (m i));rw [←eq]; field_simp;ring

lemma Regime.scaled (a : ℕ→ℝ) (h : Lim (fun i => a i/m i) 1) :
    Lim (fun i => log (a i)-l_ i) 0 ∧ Lim (fun i => log (a i)/l_ i) 1 ∧
    Lim (fun i => m i/a i) 1 := by
  have pos := h.eventually (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))
  have validA : ∀ᶠ i in atTop,0<a i := by
    filter_upwards [pos,r.mt.eventually_gt_atTop 0] with i hp hm
    exact (div_pos_iff_of_pos_right hm).mp hp
  have diff : Lim (fun i => log (a i)-l_ i) 0 := by
    have hl := h.log (by norm_num)
    rw [log_one] at hl
    apply hl.congr'
    filter_upwards [validA,r.mt.eventually_gt_atTop 0] with i p q using log_div p.ne' q.ne'
  have dl := diff.div_atTop r.logtop
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).add dl
  simp only [add_zero] at lim
  refine ⟨diff,lim.congr' ?_,?_⟩
  · filter_upwards [r.logtop.eventually_gt_atTop 0] with i l0
    change 1+(log (a i)-L (m i))/L (m i)=_;field_simp
  · simpa only [inv_one,inv_div] using h.inv₀ (by norm_num)

lemma Regime.yterms :
    Lim (fun i => (w i+s_ i)/m i) 1 ∧ Lim (fun i => (1+s_ i)/m i) 1 ∧
    Lim (fun i => (w i+m i)/m i) 1 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [←add_div,zero_add] using r.wM.add r.sM
  · simpa only [←add_div,zero_add] using r.invm.add r.sM
  · have lim := r.wM.add (tendsto_const_nhds (x:=(1:ℝ)))
    simp only [zero_add] at lim; apply lim.congr'
    filter_upwards [r.mt.eventually_gt_atTop 0] with i h;change w i/m i+1=(w i+m i)/m i;field_simp

lemma Regime.logS : Lim (fun i => log (1+s_ i)/l_ i) 1 := (r.scaled _ r.yterms.2.1).2.1
lemma Regime.gL : Lim (fun i => (1+log (w i+s_ i))/l_ i) 1 := by
  simpa only [←add_div,zero_add] using r.invL.add (r.scaled _ r.yterms.1).2.1
lemma Regime.hL : Lim (fun i => h (s_ i) (w i)/(m i*l_ i)) 1 := by
  have lower := r.yterms.2.1.mul r.logS
  have upper := r.sM.mul r.gL
  simp only [one_mul] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper _ _
  · filter_upwards [r.mt.eventually_gt_atTop 0,r.logtop.eventually_gt_atTop 0,r.valid] with i m0 l0 v
    rw [div_mul_div_comm];exact div_le_div_of_nonneg_right (h_atleast v.2.1 v.2.2) (mul_pos m0 l0).le
  · filter_upwards [r.mt.eventually_gt_atTop 0,r.logtop.eventually_gt_atTop 0,r.valid] with i m0 l0 v
    rw [div_mul_div_comm];apply div_le_div_of_nonneg_right _ (mul_pos m0 l0).le
    have hy : 0<w i+s_ i := by try dsimp only; linarith [v.2.1,v.2.2]
    have wp : 0<w i := by linarith [v.2.2]
    have e := (le_div_iff₀ wp).mp (ell_upper wp hy)
    change (w i+s_ i)*log (w i+s_ i)-w i*log (w i) ≤ s_ i*(1+log (w i+s_ i))
    nlinarith only [e]
lemma Regime.alim : Lim (fun i => a (s_ i)) 1 := by
  have invs := r.invL.div r.logS (by norm_num)
  simp only [zero_div] at invs
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub (invs.const_mul cc)
  simp only [mul_zero,sub_zero] at lim
  apply lim.congr'
  filter_upwards [r.logtop.eventually_gt_atTop 0,r.valid] with i l0 v
  have hs := log_pos (show 1<1+s_ i by linarith [v.2.1])
  dsimp [a,cc]; change _ = 1-log 2/log (1+S (m i) (y i)); field_simp [l0.ne',hs.ne']
lemma Regime.ellL : Lim (fun i => ell (s_ i) (w i)/l_ i) 1 := by
  simpa only [ell,←sub_div,sub_zero] using (r.scaled _ r.yterms.1).2.1.sub r.logwL

lemma Regime.faclim : Lim (fun i => fac (m i) (y i) (w i)) 1 := by
  have lim := r.yterms.2.2.sub (r.yM.div_const 2)
  norm_num at lim
  have lim' := lim.inv₀ (by norm_num)
  simp only [inv_one] at lim'
  apply lim'.congr'
  filter_upwards [r.mt.eventually_gt_atTop 0] with i h
  dsimp [fac,base]
  rw [show (w i+m i)/m i-y i/m i/2=(w i+m i-y i/2)/m i by ring,inv_div]
end
end HeavyMono.First
