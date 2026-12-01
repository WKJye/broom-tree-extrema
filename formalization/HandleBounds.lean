import Crossing

noncomputable section
open Real Set
namespace HeavyMono.First

def cc : ℝ := log 2
def L (m : ℝ) := log m
def z (m : ℝ) := sqrt (L m)
def Q (m w : ℝ) := (w+m)/m
def j (m s : ℝ) := m-s
def X (m s : ℝ) := (j m s+1)*z m/m
def b (m s w : ℝ) := Q m w-j m s/(2*m)
def K (m w : ℝ) := 1+log (Q m w)
def U (m s w : ℝ) :=
    (K m w/z m+cc*((L m+K m w)/log (1+s))/X m s+X m s/(2*Q m w))/b m s w
def A (m : ℝ) := cc-L m/m
def B (m s w : ℝ) := 2*Q m w*(Q m w*U m s w+cc/z m+z m/(2*Q m w*m))

lemma ccpos : 0<cc := log_pos (by norm_num)
lemma Qone {m w : ℝ} (hm : 0<m) (hw : 1≤w) : 1≤Q m w := (one_le_div hm).mpr (by linarith)
lemma bpos {m s w : ℝ} (hm : 0<m) (hs : 1≤s) (hsm : s≤m) (hw : 1≤w) : 0<b m s w := by
  have eq : b m s w=(w+(m+s)/2)/m := by dsimp [b,Q,j]; ring
  rw [eq]; exact div_pos (by linarith) hm
lemma xpos {m s : ℝ} (hm : 1<m) (hs : s≤m) : 0<X m s := by
  have hz : 0<z m := sqrt_pos.mpr (log_pos hm)
  dsimp [X,j]; exact div_pos (mul_pos (by linarith) hz) (by linarith)
lemma denominator_eq {m : ℝ} (hm : 0<m) (s w : ℝ) :
    massDen m s w = (j m s+1)*m*b m s w := by
  dsimp [j,massDen,b,Q]; field_simp; ring
lemma score_scaled {m s w : ℝ} (hm : 1<m) (hs : 1≤s) (hsm : s≤m) (hw : 1≤w) :
    m*score m s w= numer m s w/((j m s+1)*b m s w) := by
  have h1 : 0<j m s+1 := by dsimp [j];linarith
  have hb := bpos (by linarith) hs hsm hw
  unfold score; rw [denominator_eq (by linarith : 0<m)]
  field_simp [show m≠0 by linarith]; ring
lemma h_atleast {s w : ℝ} (hs : 1≤s) (hw : 1≤w) : (1+s)*log (1+s) ≤ h s w := by
  have mono : MonotoneOn (h s) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro t ht; exact (h_deriv (by linarith [mem_Ici.mp ht]) (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
    · intro t ht; have hp : 1≤t := interior_subset ht
      exact (h_deriv (by linarith) (by linarith)).differentiableAt.differentiableWithinAt
    intro t ht; have hp : 1≤t := interior_subset ht
    rw [(h_deriv (x:=s) (by linarith) (by linarith)).deriv]
    exact (ell_pos hp (by linarith)).le
  simpa [h] using mono (left_mem_Ici : (1:ℝ)∈Ici 1) hw hw

lemma h_bounds {m s w : ℝ} (hm : 1<m) (hs : 1≤s) (hsm : s≤m) (hw : 1≤w) :
    j m s*L m ≤ h m w-h s w ∧ h m w-h s w ≤ j m s*(L m+K m w) ∧
      h s w≤ s*(L m+K m w) := by
  have y0 : 0<w+s := by linarith
  have ym : 0<w+m := by linarith
  have qm := Qone (by linarith : 0<m) hw
  have decom : L m+K m w = 1+log (w+m) := by
    dsimp [L,K,Q]; rw [log_div ym.ne' (by linarith)]; ring
  rw [decom]
  have ls := log_le_log y0 (by linarith : w+s≤w+m)
  have lm := log_le_log (by linarith : 0<m) (by linarith : m≤w+m)
  have up := (le_div_iff₀ y0).mp (ell_upper y0 ym)
  have su := (le_div_iff₀ (by linarith : 0<w)).mp (ell_upper (by linarith : 0<w) y0)
  dsimp [h,j,L]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hsm) (sub_nonneg.mpr lm),
      mul_nonneg y0.le (sub_nonneg.mpr ls)]
  constructor
  · nlinarith only [up]
  · nlinarith only [su,mul_nonneg (show 0≤s by linarith) (sub_nonneg.mpr ls)]

lemma numerator_bounds {m s w : ℝ} (hm : 1<m) (hs : 1≤s) (hsm : s≤m) (hw : 1≤w) :
    j m s * L m + cc*s ≤ numer m s w ∧
      numer m s w ≤ j m s*(L m+K m w)+cc*m*((L m+K m w)/log (1+s)) := by
  have lo := h_bounds hm hs hsm hw
  have cpos := ccpos
  have logS : 0<log (1+s) := log_pos (by linarith)
  have form : numer m s w = (h m w-h s w)+cc*(h s w/log (1+s)) := by
    dsimp [numer,f,a,cc]; ring
  have bot : s≤h s w/log (1+s) := by
    apply (le_div_iff₀ logS).mpr
    nlinarith only [h_atleast hs hw,logS]
  have cap : 0≤L m+K m w := by
    have hm' : 0<log m := log_pos hm
    have hm'' := log_nonneg (Qone (by linarith : 0<m) hw)
    dsimp [L,K]; linarith
  rw [form]
  constructor
  · exact add_le_add lo.1 (mul_le_mul_of_nonneg_left bot cpos.le)
  · have top : h s w/log (1+s) ≤ m*((L m+K m w)/log (1+s)) := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (lo.2.2.trans (mul_le_mul_of_nonneg_right hsm cap)) logS.le
    linarith only [lo.2.1,mul_le_mul_of_nonneg_left top cpos.le,mul_assoc cc m ((L m+K m w)/log (1+s))]

lemma ub_nonneg {m s w : ℝ} (hm : 1<m) (hs : 1≤s) (hsm : s≤m) (hw : 1≤w) : 0≤U m s w := by
  have hz : 0<z m := sqrt_pos.mpr (log_pos hm)
  have hL : 0<L m := log_pos hm
  have qc := Qone (by linarith : 0<m) hw
  have hk : 0<K m w := by dsimp [K]; linarith [log_nonneg qc]
  have qb : 0<Q m w := by linarith
  have logS : 0<log (1+s) := log_pos (by linarith)
  have hxx := xpos hm hsm
  have hd := bpos (by linarith : 0<m) hs hsm hw
  have c := ccpos
  unfold U; positivity

/-- Non-asymptotic upper bound from a concrete admissible competitor. -/
lemma trial_upper {m s w : ℝ} (hm : 1<m) (hs : 1≤s) (hsm : s≤m) (hw : 1≤w) :
    m*score m s w ≤ L m/Q m w+z m*U m s w := by
  have hz : 0<z m := sqrt_pos.mpr (log_pos hm)
  have hL : 0<L m := log_pos hm
  have zsq : z m^2=L m := sq_sqrt hL.le
  have hq := Qone (by linarith : 0<m) hw
  have qp : 0<Q m w := by linarith
  have hk : 0<K m w := by dsimp [K]; linarith [log_nonneg hq]
  have hd := bpos (by linarith : 0<m) hs hsm hw
  have hxx := xpos hm hsm
  have nj : 0≤j m s := sub_nonneg.mpr hsm
  have jp : 0<j m s+1 := by linarith
  have num := (numerator_bounds hm hs hsm hw).2
  rw [score_scaled hm hs hsm hw]
  apply (div_le_iff₀ (mul_pos jp hd)).mpr
  calc
    _ ≤ j m s*(L m+K m w)+cc*m*((L m+K m w)/log (1+s)) := num
    _ ≤ _ := by
      have iden : (L m/Q m w + z m*U m s w)*((j m s+1)*b m s w) -
          (j m s*(L m+K m w)+cc*m*((L m+K m w)/log (1+s))) =
          L m + K m w + (j m s+1)*L m/(2*m*Q m w) := by
        have ub : U m s w*b m s w=K m w/z m+cc*((L m+K m w)/log (1+s))/X m s+X m s/(2*Q m w) :=
          div_mul_cancel₀ _ hd.ne'
        rw [show (L m/Q m w + z m*U m s w)*((j m s+1)*b m s w) =
          (j m s+1)*(L m/Q m w*b m s w + z m*(U m s w*b m s w)) by ring,ub]
        let r := cc*((L m+K m w)/log (1+s))
        have xc : (j m s+1)*z m*(r/X m s)=m*r := by
          rw [show X m s=(j m s+1)*z m/m from rfl,div_div_eq_mul_div]
          field_simp [mul_ne_zero jp.ne' hz.ne']; ring
        have kc : z m*(K m w/z m)=K m w := by field_simp
        rw [show (j m s+1)*(L m/Q m w*b m s w + z m*
            (K m w/z m+cc*((L m+K m w)/log (1+s))/X m s+X m s/(2*Q m w))) =
            (j m s+1)*(L m/Q m w*b m s w) + (j m s+1)*(z m*(K m w/z m)) +
            (j m s+1)*z m*(r/X m s) + (j m s+1)*z m*(X m s/(2*Q m w)) by dsimp [r];ring,
          xc,kc]
        dsimp [b,X,r]
        field_simp [show m≠0 by linarith,qp.ne', (log_pos (by linarith : 1<1+s)).ne']
        rw [←zsq]; ring
      have hh : 0≤L m + K m w + (j m s+1)*L m/(2*m*Q m w) := by positivity
      linarith only [hh,iden]

/-- Quantitative localization of every optimizer. No prior range for its handle is assumed. -/
theorem optimizer_quadratic {m s t w : ℝ} (hm : 1<m) (hs : 1≤s) (hsm : s≤m)
    (ht : 1≤t) (htm : t≤m) (hw : 1≤w) (best : score m s w ≤ score m t w) :
    (X m s)^2 + 2*Q m w*A m ≤ B m t w*X m s := by
  have hz : 0<z m := sqrt_pos.mpr (log_pos hm)
  have hL : 0<L m := log_pos hm
  have zsq : z m^2=L m := sq_sqrt hL.le
  have hq := Qone (by linarith : 0<m) hw
  have qp : 0<Q m w := by linarith
  have hd := bpos (by linarith : 0<m) hs hsm hw
  have nj : 0≤j m s := sub_nonneg.mpr hsm
  have jp : 0<j m s+1 := by linarith
  have hxx := xpos hm hsm
  have m0 : 0<m := by linarith
  have uu := ub_nonneg hm ht htm hw
  have cap := (mul_le_mul_of_nonneg_left best m0.le).trans (trial_upper hm ht htm hw)
  rw [score_scaled hm hs hsm hw] at cap
  have ca := (div_le_iff₀ (mul_pos jp hd)).mp cap
  have ne := (numerator_bounds hm hs hsm hw).1.trans ca
  have eq : B m t w * X m s - (X m s ^ 2 + 2 * Q m w * A m) =
      (2*Q m w/m) * ((L m/Q m w + z m*U m t w)*((j m s+1)*b m s w) -
      (j m s*L m+cc*s) + cc + z m*U m t w*(j m s+1)*j m s/(2*m)) := by
    dsimp [B,A,X,b]
    field_simp [qp.ne',m0.ne',hz.ne']
    rw [←zsq]
    dsimp [j]; ring
  have hnon : 0≤(L m/Q m w + z m*U m t w)*((j m s+1)*b m s w) -
      (j m s*L m+cc*s) + cc + z m*U m t w*(j m s+1)*j m s/(2*m) := by
    exact add_nonneg (add_nonneg (sub_nonneg.mpr ne) ccpos.le) (by positivity)
  linarith only [eq,mul_nonneg (by positivity : 0≤2*Q m w/m) hnon]
end HeavyMono.First
