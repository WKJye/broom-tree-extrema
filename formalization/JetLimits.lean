import JetInputs
noncomputable section
open Real Set Filter
open scoped Topology
namespace HeavyMono.First

def scaledH (m y : ℝ) := D y*z m/m

private lemma local_norm {m y w : ℝ} (hm : 1<m) (hy : 0≤y) (hs : 1≤S m y) (hw : 1≤w) :
    0<m ∧ 0<D y ∧ 0<base m y w ∧ 0<L m ∧ 0<z m ∧ 0<scaledH m y := by
  have a : 0<D y := by dsimp [D]; linarith
  have b : 0<base m y w := by dsimp [base]; dsimp [S] at hs;linarith
  have c : 0<L m := log_pos hm
  have d : 0<z m := sqrt_pos.mpr c
  exact ⟨by linarith,a,b,c,d,div_pos (mul_pos a d) (by linarith)⟩

lemma normalize_jj {m y w : ℝ} (hm : 1<m) (hy : 0≤y) (hs : 1≤S m y) (hw : 1≤w) :
    Yjj m y w*(D y)^3/m =
      fac m y w*((m*Pjj m y w)*(D y/m)^2-2*(G m y w/m))+
      (fac m y w)^2*(G m y w/m)*(D y/m)+
      (fac m y w)^3/2*(HJ m y w/L m)*(scaledH m y)^2*(D y/m) := by
  obtain ⟨mp,dp,bp,lp,zp,sp⟩ := local_norm hm hy hs hw
  have zsq : z m^2=L m := sq_sqrt lp.le
  dsimp [Yjj,A2,A1,fac,scaledH]
  field_simp [mp.ne',dp.ne',bp.ne',lp.ne'];rw [←zsq];ring
lemma normalize_jw {m y w : ℝ} (hm : 1<m) (hy : 0≤y) (hs : 1≤S m y) (hw : 1≤w) :
    Yjw m y w*m^2/L m =
      fac m y w*((D y/m)*(m*Pjw m y w)-Pw m y w)/(scaledH m y)^2-
      (fac m y w)^2*(G m y w/m)/(scaledH m y)^2+
      (fac m y w)^2*Pw m y w/(2*scaledH m y*z m)-
      (fac m y w)^3*(HJ m y w/L m) := by
  obtain ⟨mp,dp,bp,lp,zp,sp⟩ := local_norm hm hy hs hw
  have zsq : z m^2=L m := sq_sqrt lp.le
  dsimp [Yjw,A1w,A1,fac,scaledH]
  field_simp [mp.ne',dp.ne',bp.ne',lp.ne',zp.ne'];rw [←zsq];ring
lemma normalize_j {m y w : ℝ} (hm : 1<m) (hy : 0≤y) (hs : 1≤S m y) (hw : 1≤w) :
    Yj m y w*m/L m =
      fac m y w*(G m y w/m)/(scaledH m y)^2+
      (fac m y w)^2/2*(HJ m y w/L m) := by
  obtain ⟨mp,dp,bp,lp,zp,sp⟩ := local_norm hm hy hs hw
  have zsq : z m^2=L m := sq_sqrt lp.le
  dsimp [Yj,A1,fac,scaledH]
  field_simp [mp.ne',dp.ne',bp.ne',lp.ne',zp.ne'];rw [←zsq];ring

section
variable {m y w : ℕ→ℝ} {α : ℝ} (r : Regime m y w α)
include r
lemma Regime.YjjLimit : Lim (fun i => Yjj (m i) (y i) (w i)*D (y i)^3/m i) (2*cc) := by
  have a1 := r.faclim.mul ((r.pj2m.mul (r.JM.pow 2)).sub (r.goverm.const_mul 2))
  have a2 := ((r.faclim.pow 2).mul r.goverm).mul r.JM
  have a3 := ((((r.faclim.pow 3).div_const 2).mul r.aval).mul (r.handle.pow 2)).mul r.JM
  have out := (a1.add a2).add a3
  convert out.congr' ?_ using 1
  · norm_num
  filter_upwards [r.valid,r.mt.eventually_gt_atTop 1] with i v he
  exact (normalize_jj he v.1 v.2.1 v.2.2).symm
lemma Regime.YjwLimit : Lim (fun i => Yjw (m i) (y i) (w i)*m i^2/L (m i)) (-1) := by
  have sh := r.handle.pow 2
  have ap := r.ap
  have a1 := (r.faclim.mul ((r.JM.mul r.pmjw).sub r.pmw)).div sh (by positivity)
  have a2 := ((r.faclim.pow 2).mul r.goverm).div sh (by positivity)
  have aux := ((r.faclim.pow 2).mul r.pmw).div (r.handle.const_mul 2) (by positivity)
  have a3 := aux.div_atTop (ztop r.mt)
  have a4 := (r.faclim.pow 3).mul r.aval
  have out := (((a1.sub a2).add a3).sub a4)
  convert out.congr' ?_ using 1
  · norm_num
  filter_upwards [r.valid,r.mt.eventually_gt_atTop 1] with i v he
  have e := (normalize_jw he v.1 v.2.1 v.2.2).symm
  rw [div_mul_eq_div_div] at e
  exact e
lemma Regime.YjLimit : Lim (fun i => Yj (m i) (y i) (w i)*m i/L (m i)) (1/2-cc/α^2) := by
  have sh := r.handle.pow 2
  have ap := r.ap
  have out := ((r.faclim.mul r.goverm).div sh (by positivity)).add (((r.faclim.pow 2).div_const 2).mul r.aval)
  convert out.congr' ?_ using 1
  · norm_num;ring
  filter_upwards [r.valid,r.mt.eventually_gt_atTop 1] with i v he
  exact (normalize_j he v.1 v.2.1 v.2.2).symm
lemma Regime.YjjScaled : Lim (fun i => Yjj (m i) (y i) (w i)*m i^2/(z (m i))^3) (2*cc/α^3) := by
  have ap := r.ap
  have out := r.YjjLimit.div (r.handle.pow 3) (by positivity)
  apply out.congr'
  filter_upwards [r.valid,r.mt.eventually_gt_atTop 1] with i v he
  obtain ⟨mp,dp,bp,lp,zp,sp⟩ := local_norm he v.1 v.2.1 v.2.2
  change (Yjj (m i) (y i) (w i)*D (y i)^3/m i)/(D (y i)*z (m i)/m i)^3=_
  field_simp [mp.ne',dp.ne',zp.ne'];ring
end
end HeavyMono.First
