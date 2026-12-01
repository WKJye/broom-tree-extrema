import Curves

noncomputable section
open Real Set
namespace HeavyMono

def q (t x w : ℝ) := qone t x w / qnum t x w
def numer (m t w : ℝ) := h m w-f t w
def numerD (m t w : ℝ) := ell m w-a t*ell t w

lemma q_pos {t x w : ℝ} (hw : 1≤w) (ht : 1≤t) (h : t<x) : 0<q t x w :=
  div_pos (qone_pos hw ht h) (qnum_pos hw ht h)
lemma q_mul_num {t x w : ℝ} (hw : 1≤w) (ht : 1≤t) (h : t<x) :
    q t x w*qnum t x w=qone t x w := by
  dsimp [q]; field_simp [(qnum_pos hw ht h).ne']
lemma len_times_ell {w x : ℝ} (hw : 1≤w) (hx : 1≤x) :
    len w x*ell x w=h x w := by
  have h0 := (ell_pos hw (by linarith : 0<x)).ne'
  rw [h_expand]
  dsimp [len,p]; field_simp; ring
lemma lenq_identity {w t x : ℝ} (hw : 1≤w) (ht : 1≤t) (h : t<x) :
    len w x*q t x w =
      1-a t*ell t w*((len w x-len w t)/qnum t x w) := by
  have hQ := (qnum_pos hw ht h).ne'
  dsimp [q]; field_simp
  unfold qone qnum f
  rw [←len_times_ell hw (by linarith : 1≤x),←len_times_ell hw ht]
  ring

lemma lenq_le_one {w t x : ℝ} (hw : 1≤w) (ht : 1≤t) (h : t<x) : len w x*q t x w≤1 := by
  rw [lenq_identity hw ht h]
  have d := len_mono hw ht (le_trans ht h.le) h.le
  have hmm := div_nonneg (sub_nonneg.mpr d) (qnum_pos hw ht h).le
  linarith [mul_nonneg (mul_nonneg (a_nonneg ht) (ell_pos hw (by linarith : 0<t)).le) hmm]

lemma lenq_mono {w t s m : ℝ} (hw : 1≤w) (ht : 1≤t) (hs : t<s) (hm : s≤m) :
    len w s*q t s w ≤ len w m*q t m w := by
  have htm := hs.trans_le hm
  let S := slope (len w) t
  let T := slope (fun z => f z w) t
  have smem : s ∈ Ici (1:ℝ) \ {t} := ⟨ht.trans hs.le, hs.ne'⟩
  have mmem : m ∈ Ici (1:ℝ) \ {t} := ⟨ht.trans htm.le,htm.ne'⟩
  have aS : S m ≤ S s := (len_concave hw).slope_anti ht smem mmem hm
  have aT : T s ≤ T m := (f_convex hw).slope_mono ht smem mmem hm
  have hS : 0≤S s := by
    dsimp [S]; rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (len_mono hw ht (ht.trans hs.le) hs.le)) (sub_nonneg.mpr hs.le)
  have hT (z : ℝ) (hz : t<z) : 0<T z := by
    dsimp [T]; rw [slope_def_field]
    exact div_pos (qnum_pos hw ht hz) (sub_pos.mpr hz)
  have ratio : S m/T m ≤ S s/T s := (div_le_div_iff₀ (hT m htm) (hT s hs)).mpr
    ((mul_le_mul_of_nonneg_right aS (hT s hs).le).trans (mul_le_mul_of_nonneg_left aT hS))
  have simplify (z : ℝ) (hz : t<z) : S z/T z=(len w z-len w t)/qnum t z w := by
    dsimp [S,T]; rw [slope_def_field,slope_def_field]
    dsimp [qnum]; field_simp [(sub_pos.mpr hz).ne']
  rw [simplify m htm,simplify s hs] at ratio
  rw [lenq_identity hw ht hs,lenq_identity hw ht htm]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left ratio
    (mul_nonneg (a_nonneg ht) (ell_pos hw (by linarith : 0<t)).le)) 1

lemma yq_mono {w t s m : ℝ} (hw : 1≤w) (ht : 1≤t) (hs : t<s) (hm : s≤m) :
    (w+s)*q t s w ≤ (w+m)*q t m w := by
  have htm := hs.trans_le hm
  have ys : 0<w+s := by linarith
  have ym : 0<w+m := by linarith
  have order := (div_le_div_iff₀ ym ys).mp (len_over_y_anti hw (ht.trans hs.le) (ht.trans htm.le) hm)
  have pair := lenq_mono hw ht hs hm
  apply (le_of_mul_le_mul_left _ (len_pos hw (ht.trans hs.le)))
  nlinarith only [mul_le_mul_of_nonneg_left pair ys.le, mul_le_mul_of_nonneg_right order (q_pos hw ht htm).le]

lemma offset_strict {w t s m : ℝ} (hw : 1≤w) (ht : 1≤t) (hs : t+1≤s) (hm : s<m) :
    1/gap t m w-q t m w < 1/gap t s w-q t s w := by
  have ts : t<s := by linarith
  have ds : 0<gap t s w := by unfold gap; linarith
  have dm : 0<gap t m w := by unfold gap; linarith
  have ys : 0<w+s := by linarith
  have ym : 0<w+m := by linarith
  have a1 := sharp_secant_bound ht hs hw
  have a2 := q_mul_num hw ht ts
  have small : 2*(gap t s w)^2*q t s w < w+s := by
    apply lt_of_mul_lt_mul_right _ (qnum_pos hw ht ts).le
    calc
      2*gap t s w^2*q t s w*qnum t s w = 2*gap t s w^2*qone t s w := by rw [mul_assoc, a2]
      _ < _ := a1
  have geom : (w+s)*gap t m w ≤ (w+m)*gap t s w := by
    unfold gap
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm.le) (by linarith : 0≤w+t-1)]
  have cross : 2*gap t s w*gap t m w*q t s w < w+m := by
    apply lt_of_mul_lt_mul_right _ ds.le
    nlinarith only [mul_lt_mul_of_pos_right small dm,geom]
  have a3 := yq_mono hw ht ts hm.le
  have diff : q t s w-q t m w ≤ (m-s)*q t s w/(w+m) := by
    apply (le_div_iff₀ ym).mpr; linarith only [a3, show
      (q t s w-q t m w)*(w+m) - (m-s)*q t s w =
      (w+s)*q t s w-(w+m)*q t m w by ring]
  have rhs : (m-s)*q t s w/(w+m) < (m-s)/(2*gap t s w*gap t m w) := by
    apply (div_lt_div_iff₀ ym (by positivity)).mpr
    nlinarith only [mul_lt_mul_of_pos_left cross (sub_pos.mpr hm)]
  have exactD : (m-s)/(2*gap t s w*gap t m w)=1/gap t s w-1/gap t m w := by
    field_simp; unfold gap; ring
  linarith only [diff,rhs,exactD]

lemma offset_anti {w t s m : ℝ} (hw : 1≤w) (ht : 1≤t) (hs : t+1≤s) (hm : s≤m) :
    1/gap t m w-q t m w ≤ 1/gap t s w-q t s w := by
  rcases hm.eq_or_lt with h|h
  · subst m; rfl
  · exact (offset_strict hw ht hs h).le

lemma numer_split (m t w : ℝ) : numer m t w=qnum t m w+(1-a m)*h m w := by
  dsimp [numer,qnum,f]; ring
lemma h_pos {w x : ℝ} (hw : 1≤w) (hx : 1≤x) : 0<h x w := by
  rw [←len_times_ell hw hx]; exact mul_pos (len_pos hw hx) (ell_pos hw (by linarith))
lemma numer_pos {w m t : ℝ} (hw : 1≤w) (ht : 1≤t) (htm : t<m) : 0<numer m t w := by
  rw [numer_split]
  exact add_pos (qnum_pos hw ht htm) (mul_pos (sub_pos.mpr (a_lt_one (ht.trans htm.le))) (h_pos hw (ht.trans htm.le)))
lemma q_le_numer_logderiv {w m t : ℝ} (hw : 1≤w) (ht : 1≤t) (htm : t<m) :
    q t m w ≤ numerD m t w/numer m t w := by
  have hm := ht.trans htm.le
  have y := lenq_le_one hw ht htm
  have he := ell_pos hw (by linarith : 0<m)
  have z : q t m w*h m w ≤ ell m w := by
    rw [←len_times_ell hw hm]; nlinarith only [mul_le_mul_of_nonneg_right y he.le]
  apply (le_div_iff₀ (numer_pos hw ht htm)).mpr
  rw [numer_split,mul_add,q_mul_num hw ht htm]
  unfold qone numerD
  nlinarith only [mul_le_mul_of_nonneg_left z (sub_pos.mpr (a_lt_one hm)).le]

end HeavyMono
