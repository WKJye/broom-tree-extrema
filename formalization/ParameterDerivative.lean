import FirstSharp
noncomputable section
open Real Set Filter
open scoped Topology Classical
namespace HeavyMono.First

def Pm (m y w : ℝ) := 1+log (w+m)-Pj m y w
def Yjm (m y w : ℝ) :=
  (1/base m y w-m/base m y w^2)*A1 m y w+
  fac m y w*((D y*(-Pjj m y w)-Pm m y w)/(D y)^2)+
  (1/(2*base m y w^2)-m/base m y w^3)*HJ m y w+
  m/(2*base m y w^2)*(Pm m y w/D y)

lemma dYmJ {m y w : ℝ} (hy : 0≤y) (hs : y+1≤m) (hw : 1≤w) :
    HasDerivAt (fun u=>Yj u y w) (Yjm m y w) m := by
  obtain ⟨hm,sp,hd,hb⟩ := geo hy hs hw
  have ds : HasDerivAt (fun u=>S u y) 1 m := (hasDerivAt_id m).sub_const y
  have dp : HasDerivAt (fun u=>P u y w) (Pm m y w) m := by
    convert (h_dx (by linarith : 0<w+m)).sub ((F1x sp hw).comp m ds) using 1
    dsimp [Pm,Pj];ring
  have pj : HasDerivAt (fun u=>Pj u y w) (-Pjj m y w) m := by
    convert (F2x sp hw).comp m ds using 1;dsimp [Pjj];ring
  have db : HasDerivAt (fun u=>base u y w) 1 m := ((hasDerivAt_id m).const_add w).sub_const _
  have df := (hasDerivAt_id m).div db hb
  have da := ((pj.const_mul (D y)).sub dp).div_const ((D y)^2)
  have dd := (hasDerivAt_id m).div ((db.pow 2).const_mul 2) (mul_ne_zero (by norm_num : (2:ℝ)≠0) (pow_ne_zero 2 hb))
  convert ((df.mul da).add (dd.mul (dp.div_const (D y)))) using 1
  dsimp [Yjm,fac,A1,G,HJ];field_simp;ring

lemma normalize_jm {m y w : ℝ} (hm : 1<m) (lo : 0≤y) (hi : y+1≤m) (hw : 1≤w) :
    Yjm m y w*m^2/L m =
    (fac m y w-(fac m y w)^2)*(G m y w/m)/(scaledH m y)^2+
    fac m y w*((D y/m)*(-(m*Pjj m y w))-Pm m y w)/(scaledH m y)^2+
    ((fac m y w)^2/2-(fac m y w)^3)*(HJ m y w/L m)+
    (fac m y w)^2*Pm m y w/(2*scaledH m y*z m) := by
  obtain ⟨mp,_,dp,bp⟩ := geo lo hi hw
  have lp : 0<L m := log_pos hm
  have zp : 0<z m := sqrt_pos.mpr lp
  have zz : z m^2=L m := sq_sqrt lp.le
  dsimp [Yjm,fac,A1,scaledH]; field_simp [mp.ne',dp,bp,lp.ne',zp.ne'];rw [←zz];ring

lemma Regime.YjmLimit {m y w : ℕ→ℝ} {α : ℝ} (r : Regime m y w α) :
    Lim (fun n=>Yjm (m n) (y n) (w n)*m n^2/L (m n)) (-cc/α^2-1/2) := by
  have pm : Lim (fun n=>Pm (m n) (y n) (w n)) cc := by
    have out := ((tendsto_const_nhds (x:=(1:ℝ))).add (r.scaled _ r.yterms.2.2).1).sub r.pjOffset
    convert out.congr (fun n=>show _=Pm (m n) (y n) (w n) by dsimp [Pm];ring) using 1
    ring
  have ap := r.ap
  have sh := r.handle.pow 2
  have h1 := ((r.faclim.sub (r.faclim.pow 2)).mul r.goverm).div sh (by positivity)
  have h2 := (r.faclim.mul ((r.JM.mul r.pj2m.neg).sub pm)).div sh (by positivity)
  have h3 := (((r.faclim.pow 2).div_const 2).sub (r.faclim.pow 3)).mul r.aval
  have h4 := (((r.faclim.pow 2).mul pm).div (r.handle.const_mul 2) (by positivity)).div_atTop (ztop r.mt)
  have out := ((h1.add h2).add h3).add h4
  convert out.congr' ?_ using 1
  · norm_num;ring
  filter_upwards [r.mt.eventually_gt_atTop 1,r.valid] with n mh v
  have e := (normalize_jm mh v.1 (by dsimp [S] at v;linarith [v.2.1]) v.2.2).symm
  rw [div_mul_eq_div_div] at e
  exact e

lemma parameter_mvt {m y : ℝ} (lo : 0≤y) (hi : y+2≤m) :
    ∃ p : ℝ×ℝ,p.1∈Icc m (m+1) ∧ p.2∈Icc y (y+1) ∧
      delta (m+1) y 1-delta m y 1=Yjm p.1 p.2 1 := by
  have d (x : ℝ) (hx : x∈Icc y (y+1)) := by
    have l := lo.trans hx.1
    obtain ⟨_,hs,hd,hb⟩ := geo (m:=m) l (by linarith [hx.2]) (le_rfl : (1:ℝ)≤1)
    obtain ⟨_,hs',_,hb'⟩ := geo (m:=m+1) l (by linarith [hx.2]) (le_rfl : (1:ℝ)≤1)
    exact (dYj hs' le_rfl hd hb').sub (dYj hs le_rfl hd hb)
  obtain ⟨x,hx,e1⟩ := mvt_pair (show y<y+1 by linarith) d
  have d2 (u : ℝ) (hu : u∈Icc m (m+1)) := dYmJ (y:=x) (by linarith [hx.1])
    (by linarith [hx.2,hu.1] : x+1≤u) (le_rfl : (1:ℝ)≤1)
  obtain ⟨u,hu,e2⟩ := mvt_pair (show m<m+1 by linarith) d2
  rw [show y+1-y=1 by ring,one_mul] at e1;rw [show m+1-m=1 by ring,one_mul] at e2
  exact ⟨(u,x),⟨hu.1.le,hu.2.le⟩,⟨hx.1.le,hx.2.le⟩,by dsimp [delta] at *;linarith only [e1,e2]⟩
end HeavyMono.First
