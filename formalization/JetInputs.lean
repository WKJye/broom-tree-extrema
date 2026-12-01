import JetScales
noncomputable section
open Real Set Filter
open scoped Topology
namespace HeavyMono.First
section
variable {m y w : ℕ→ℝ} {α : ℝ} (r : Regime m y w α)
include r
local notation "s_" => (fun i => S (m i) (y i))
local notation "l_" => (fun i => L (m i))
local notation "ℓ_" => (fun i => log (1+s_ i))
local notation "j_" => (fun i => D (y i))
lemma Regime.logRatio : Lim (fun i => l_ i/ℓ_ i) 1 := by
  simpa only [inv_one,inv_div] using r.logS.inv₀ (by norm_num)
lemma Regime.invLogS : Lim (fun i => 1/ℓ_ i) 0 := by
  have lim := r.invL.mul r.logRatio
  simp only [zero_mul] at lim
  apply lim.congr'
  filter_upwards [r.logtop.eventually_gt_atTop 0] with i h
  change (1/L (m i))*(L (m i)/_)=_; field_simp
lemma Regime.aaScale : Lim (fun i => m i*aa (s_ i)*l_ i) 0 := by
  have lim := (((r.scaled _ r.yterms.2.1).2.2.mul r.logRatio).mul r.invLogS).const_mul (log 2)
  norm_num at lim
  apply lim.congr'
  filter_upwards [r.valid] with i v
  have hl := log_pos (show 1<1+s_ i by linarith [v.2.1])
  have hs : 0<1+s_ i := by linarith [v.2.1]
  dsimp [aa];field_simp [hl.ne',hs.ne'];ring
lemma Regime.abScale : Lim (fun i => m i^2*ab (s_ i)*l_ i) 0 := by
  have ratio : Lim (fun i => (ℓ_ i+2)/ℓ_ i) 1 := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).add (r.invLogS.const_mul 2)
    norm_num at h
    apply h.congr'
    filter_upwards [r.valid] with i v; have hl := log_pos (show 1<1+s_ i by linarith [v.2.1])
    field_simp [hl.ne']
  have lim := (((((r.scaled _ r.yterms.2.1).2.2.pow 2).mul ratio).mul r.logRatio).mul r.invLogS).const_mul (-log 2)
  norm_num at lim
  apply lim.congr'
  filter_upwards [r.valid] with i v
  have hl := log_pos (show 1<1+s_ i by linarith [v.2.1])
  have hs : 0<1+s_ i := by linarith [v.2.1]
  dsimp [ab];field_simp [hl.ne',hs.ne'];ring
lemma Regime.pjOffset : Lim (fun i => Pj (m i) (y i) (w i)-l_ i) (1-cc) := by
  have term := r.aaScale.mul r.hL
  have diff := (tendsto_const_nhds (x:=(1:ℝ))).add (r.scaled _ r.yterms.1).1
  have rat := (r.gL.mul r.logRatio).const_mul cc
  have res := (term.add diff).sub rat
  simp only [zero_mul,zero_add,add_zero,one_mul,mul_one] at res
  apply res.congr'
  filter_upwards [r.mt.eventually_gt_atTop 0,r.logtop.eventually_gt_atTop 0,r.valid] with i m0 l0 v
  have k0 := log_pos (show 1<1+s_ i by linarith [v.2.1])
  dsimp [Pj,F1,a,cc]
  change (m i*aa (s_ i)*L (m i))*(h (s_ i) (w i)/(m i*L (m i))) +
    (1+(log (w i+s_ i)-L (m i))) - log 2*(((1+log (w i+s_ i))/L (m i))*(L (m i)/ℓ_ i)) = _
  field_simp [m0.ne',l0.ne',k0.ne'];ring
lemma Regime.pj2m : Lim (fun i => m i*Pjj (m i) (y i) (w i)) (-1) := by
  have v1 := r.abScale.mul r.hL
  have v2 := (r.aaScale.mul r.gL).const_mul 2
  have v3 := r.alim.mul (r.scaled _ r.yterms.1).2.2
  have out := ((v1.add v2).add v3).neg
  norm_num at out
  apply out.congr'
  filter_upwards [r.mt.eventually_gt_atTop 0,r.logtop.eventually_gt_atTop 0,r.valid] with i m0 l0 v
  have y0 : 0<w i+s_ i := by linarith [v.2.1,v.2.2]
  dsimp only [Pjj,F2]
  field_simp [m0.ne',l0.ne',y0.ne'];ring
lemma Regime.pmw : Lim (fun i => Pw (m i) (y i) (w i)) cc := by
  have diff := (r.scaled _ r.yterms.2.2).1.sub (r.scaled _ r.yterms.1).1
  have factor := (r.ellL.mul r.logRatio).const_mul cc
  have out := diff.add factor
  norm_num at out
  apply out.congr'
  filter_upwards [r.logtop.eventually_gt_atTop 0,r.valid] with i l0 v
  have k0 := log_pos (show 1<1+s_ i by linarith [v.2.1])
  dsimp [Pw,numerD,a,ell,cc];field_simp [l0.ne',k0.ne'];ring
lemma Regime.pmjw : Lim (fun i => m i*Pjw (m i) (y i) (w i)) 1 := by
  have out := (r.aaScale.mul r.ellL).add (r.alim.mul (r.scaled _ r.yterms.1).2.2)
  norm_num at out
  apply out.congr'
  filter_upwards [r.logtop.eventually_gt_atTop 0,r.valid] with i l0 v
  have y0 : 0<w i+s_ i := by linarith [v.2.1,v.2.2]
  change (m i*aa (s_ i)*L (m i))*(ell (s_ i) (w i)/L (m i))+
      a (s_ i)*(m i/(w i+s_ i))=m i*(aa (s_ i)*ell (s_ i) (w i)+a (s_ i)/(w i+s_ i))
  field_simp [l0.ne',y0.ne'];ring

lemma Regime.p_offset : Lim (fun i => (P (m i) (y i) (w i)-y i*l_ i)/m i) cc := by
  let cut := fun i => (h (m i) (w i)-h (s_ i) (w i)-y i*L (m i))/m i
  have Kbound : Lim (fun i => K (m i) (w i)) 1 := by
    have kl := (Aq_lim r.mt r.wM).2
    norm_num at kl
    simpa [K] using (tendsto_const_nhds (x:=(1:ℝ))).add (kl.log (by norm_num))
  have upper := r.yM.mul Kbound
  norm_num at upper
  have sandwich : ∀ᶠ i in atTop, 0≤cut i ∧ cut i≤y i/m i*K (m i) (w i) := by
    filter_upwards [r.valid,r.mt.eventually_gt_atTop 1] with i v hm
    have hsm : s_ i≤m i := by dsimp [S];linarith [v.1]
    have bounds := h_bounds hm v.2.1 hsm v.2.2
    have js : j (m i) (s_ i)=y i := by dsimp [j,S];ring
    rw [js] at bounds
    refine ⟨div_nonneg (sub_nonneg.mpr bounds.1) (by linarith),?_⟩
    change _/m i≤y i/m i*K (m i) (w i)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by linarith); linarith only [bounds.2.1,
      mul_add (y i) (L (m i)) (K (m i) (w i))]
  have cz := squeeze_zero' (sandwich.mono fun i h => h.1) (sandwich.mono fun i h => h.2) upper
  have out := cz.add ((r.hL.mul r.logRatio).const_mul cc)
  norm_num at out
  apply out.congr'
  filter_upwards [r.mt.eventually_gt_atTop 0,r.logtop.eventually_gt_atTop 0,r.valid] with i m0 l0 v
  have k0 := log_pos (show 1<1+s_ i by linarith [v.2.1])
  change cut i+cc*((h (s_ i) (w i)/(m i*L (m i)))*(L (m i)/ℓ_ i))=_
  dsimp [P,numer,f,a,cut,cc]
  field_simp [m0.ne',l0.ne',k0.ne'];ring
lemma Regime.goverm : Lim (fun i => G (m i) (y i) (w i)/m i) (-cc) := by
  have logm : Lim (fun i => L (m i)/m i) 0 := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp r.mt
  have out := ((r.JM.mul r.pjOffset).add logm).sub r.p_offset
  norm_num at out
  exact out.congr (fun i => by dsimp [G,D];ring)

lemma Regime.aval : Lim (fun i => HJ (m i) (y i) (w i)/l_ i) 1 := by
  have hdiv : Lim (fun i => m i/(D (y i)*L (m i))) 0 := by
    have out := r.invz.div r.handle r.ap.ne'
    rw [zero_div] at out
    apply out.congr'
    filter_upwards [r.mt.eventually_gt_atTop 0,r.logtop.eventually_gt_atTop 0,r.valid] with i m0 l0 v
    have ez : z (m i)^2=L (m i) := sq_sqrt l0.le
    have hzp : 0<z (m i) := sqrt_pos.mpr l0
    have dp : 0<D (y i) := by dsimp [D];linarith [v.1]
    change (1/z (m i))/(D (y i)*z (m i)/m i)=_
    rw [←ez];field_simp [m0.ne',hzp.ne',dp.ne'];ring <;> simp
  have hcoef := r.p_offset.mul hdiv
  have hd := (r.handle.div_atTop (ztop r.mt))
  have invD : Lim (fun i => 1/D (y i)) 0 := by
    have out := (z_over_m r.mt).div r.handle r.ap.ne'
    rw [zero_div] at out
    apply out.congr'
    filter_upwards [r.mt.eventually_gt_atTop 0,r.logtop.eventually_gt_atTop 0,r.valid] with i m0 l0 v
    have zp : 0<z (m i) := sqrt_pos.mpr l0
    have dp : 0<D (y i) := by dsimp [D];linarith [v.1]
    change (z (m i)/m i)/(D (y i)*z (m i)/m i)=_
    field_simp;ring
  have out := (hcoef.add (tendsto_const_nhds (x:=(1:ℝ)))).sub invD
  norm_num at out
  apply out.congr'
  filter_upwards [r.mt.eventually_gt_atTop 0,r.logtop.eventually_gt_atTop 0,r.valid] with i m0 l0 v
  have dp : 0<D (y i) := by dsimp [D];linarith [v.1]
  change (P (m i) (y i) (w i)-y i*L (m i))/m i*(m i/(D (y i)*L (m i)))+
      1-(D (y i))⁻¹=HJ (m i) (y i) (w i)/L (m i)
  dsimp [HJ];field_simp [m0.ne',l0.ne',dp.ne'];dsimp [D];ring
end
end HeavyMono.First
