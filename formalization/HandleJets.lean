import FirstTransition

noncomputable section
open Real Set Filter
namespace HeavyMono.First

def S (m y : ℝ) := m-y
def D (y : ℝ) := y+1
def base (m y w : ℝ) := w+m-y/2
def fac (m y w : ℝ) := m/base m y w
def P (m y w : ℝ) := numer m (S m y) w
def HJ (m y w : ℝ) := P m y w/D y
def Y (m y w : ℝ) := fac m y w*HJ m y w
def F1 (s w : ℝ) := aa s*h s w+a s*(1+log (w+s))
def F2 (s w : ℝ) := ab s*h s w+2*aa s*(1+log (w+s))+a s/(w+s)
def Pj (m y w : ℝ) := F1 (S m y) w
def Pjj (m y w : ℝ) := -F2 (S m y) w
def Pw (m y w : ℝ) := numerD m (S m y) w
def Pjw (m y w : ℝ) := aa (S m y)*ell (S m y) w + a (S m y)/(w+S m y)
def G (m y w : ℝ) := D y*Pj m y w-P m y w
def A1 (m y w : ℝ) := G m y w/(D y)^2
def A2 (m y w : ℝ) := Pjj m y w/D y-2*G m y w/(D y)^3
def A1w (m y w : ℝ) := (D y*Pjw m y w-Pw m y w)/(D y)^2
def Yj (m y w : ℝ) := fac m y w*A1 m y w + m/(2*base m y w^2)*HJ m y w
def Yjj (m y w : ℝ) := fac m y w*A2 m y w + m/base m y w^2*A1 m y w +
  m/(2*base m y w^3)*HJ m y w
def Yjw (m y w : ℝ) := fac m y w*A1w m y w - m/base m y w^2*A1 m y w +
  m/(2*base m y w^2)*(Pw m y w/D y)-m/base m y w^3*HJ m y w

lemma Y_score (m y w : ℝ) : Y m y w=m*score m (m-y) w := by
  dsimp [Y,fac,HJ,score,base,D,massDen,P,S]
  rw [show m-(m-y)+1=y+1 by ring,show w+(m+(m-y))/2=w+m-y/2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev];ring
lemma F1x {s w : ℝ} (hs : 1≤s) (hw : 1≤w) :
    HasDerivAt (fun z => f z w) (F1 s w) s := (a_d hs).mul (h_dx (by linarith))
lemma F2x {s w : ℝ} (hs : 1≤s) (hw : 1≤w) :
    HasDerivAt (fun z => F1 z w) (F2 s w) s := by
  have hp : 0<w+s := by linarith
  have L := (((hasDerivAt_id s).const_add w).log hp.ne').const_add 1
  convert (((aa_d hs).mul (h_dx hp)).add ((a_d hs).mul L)) using 1
  dsimp [F2]; ring
lemma dPj {m y w : ℝ} (hs : 1≤S m y) (hw : 1≤w) :
    HasDerivAt (fun z => P m z w) (Pj m y w) y := by
  have dS := (hasDerivAt_id y).const_sub m
  convert ((F1x hs hw).comp y dS).const_sub (h m w) using 1
  dsimp [Pj];ring
lemma dPjj {m y w : ℝ} (hs : 1≤S m y) (hw : 1≤w) :
    HasDerivAt (fun z => Pj m z w) (Pjj m y w) y := by
  convert (F2x hs hw).comp y ((hasDerivAt_id y).const_sub m) using 1
  dsimp [Pjj];ring
lemma dPjw {m y w : ℝ} (hs : 1≤S m y) (hw : 1≤w) :
    HasDerivAt (Pj m y) (Pjw m y w) w := by
  have hy : 0<w+S m y := by linarith
  have dlog := (((hasDerivAt_id w).add_const (S m y)).log hy.ne').const_add 1
  convert (((h_deriv (by linarith : 0<w) hy).const_mul (aa (S m y))).add
    (dlog.const_mul (a (S m y)))) using 1
  dsimp [Pjw];ring
lemma dPw {m y w : ℝ} (hm : 0<m) (hs : 1≤S m y) (hw : 1≤w) :
    HasDerivAt (P m y) (Pw m y w) w := numer_deriv (by linarith) (by linarith) (by linarith)
lemma dD (y : ℝ) : HasDerivAt D 1 y := (hasDerivAt_id y).add_const 1
lemma dbasej (m y w : ℝ) : HasDerivAt (fun z => base m z w) (-1/2) y := by
  convert ((hasDerivAt_id y).div_const 2).const_sub (w+m) using 1; ring
lemma dbasew (m y w : ℝ) : HasDerivAt (base m y) 1 w :=
  ((hasDerivAt_id w).add_const m).sub_const _
lemma dfacj {m y w : ℝ} (hb : base m y w≠0) :
    HasDerivAt (fun z => fac m z w) (m/(2*base m y w^2)) y := by
  convert (hasDerivAt_const y m).div (dbasej m y w) hb using 1; ring
lemma dfacw {m y w : ℝ} (hb : base m y w≠0) :
    HasDerivAt (fac m y) (-m/base m y w^2) w := by
  convert (hasDerivAt_const w m).div (dbasew m y w) hb using 1; ring
lemma dHJj {m y w : ℝ} (hs : 1≤S m y) (hw : 1≤w) (hd : D y≠0) :
    HasDerivAt (fun z => HJ m z w) (A1 m y w) y := by
  convert (dPj hs hw).div (dD y) hd using 1; dsimp [A1,G];ring
lemma dYj {m y w : ℝ} (hs : 1≤S m y) (hw : 1≤w) (hd : D y≠0) (hb : base m y w≠0) :
    HasDerivAt (fun z => Y m z w) (Yj m y w) y := by
  convert (dfacj hb).mul (dHJj hs hw hd) using 1; dsimp [Yj];ring
lemma dA1j {m y w : ℝ} (hs : 1≤S m y) (hw : 1≤w) (hd : D y≠0) :
    HasDerivAt (fun z => A1 m z w) (A2 m y w) y := by
  have g := ((dD y).mul (dPjj hs hw)).sub (dPj hs hw)
  convert g.div ((dD y).pow 2) (pow_ne_zero 2 hd) using 1
  dsimp [A2,G]; field_simp; ring
lemma dA1w {m y w : ℝ} (hm : 0<m) (hs : 1≤S m y) (hw : 1≤w) :
    HasDerivAt (A1 m y) (A1w m y w) w :=
  (((dPjw hs hw).const_mul (D y)).sub (dPw hm hs hw)).div_const _
lemma dYjj {m y w : ℝ} (hs : 1≤S m y) (hw : 1≤w) (hd : D y≠0) (hb : base m y w≠0) :
    HasDerivAt (fun z => Yj m z w) (Yjj m y w) y := by
  have dd := (hasDerivAt_const y m).div (((dbasej m y w).pow 2).const_mul 2)
    (mul_ne_zero (by norm_num : (2:ℝ)≠0) (pow_ne_zero 2 hb))
  convert (((dfacj hb).mul (dA1j hs hw hd)).add (dd.mul (dHJj hs hw hd))) using 1
  dsimp [Yjj];field_simp;ring
lemma dYjw {m y w : ℝ} (hm : 0<m) (hs : 1≤S m y) (hw : 1≤w) (hd : D y≠0) (hb : base m y w≠0) :
    HasDerivAt (Yj m y) (Yjw m y w) w := by
  have dd := (hasDerivAt_const w m).div (((dbasew m y w).pow 2).const_mul 2)
    (mul_ne_zero (by norm_num : (2:ℝ)≠0) (pow_ne_zero 2 hb))
  convert (((dfacw hb).mul (dA1w hm hs hw)).add (dd.mul ((dPw hm hs hw).div_const (D y)))) using 1
  dsimp [Yjw,HJ];field_simp;ring
end HeavyMono.First
