import ParameterDerivative
noncomputable section
open Real Set Filter
open scoped Topology Classical
namespace HeavyMono.First

def zeros (n : ℕ) : Set ℝ := {y | jinit n-1<y ∧ y<jinit n ∧ delta n y 1=0}
def rootHandle (n : ℕ) := if e : (zeros n).Nonempty then e.choose else 0
lemma root_valid : ∀ᶠ n : ℕ in atTop,rootHandle n∈zeros n := by
  filter_upwards [stableSigns,eventually_geo] with n s h
  have c : ContinuousOn (fun x=>delta n x 1) (Icc (jinit n-1) (jinit n)) :=
    fun x hx => (delta_deriv (m:=n) (by linarith [hx.1,h.1]) (by linarith [hx.2,h.2]) (le_rfl : (1:ℝ)≤1)).continuousAt.continuousWithinAt
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc (show jinit n-1≤jinit n by linarith) c
    (show (0:ℝ)∈Icc _ _ from ⟨s.2.le,s.1.le⟩)
  have inside : v∈zeros n := by
    refine ⟨lt_of_le_of_ne hv.1 ?_,lt_of_le_of_ne hv.2 ?_,eq⟩
    · intro e;rw [←e] at eq;exact s.2.ne eq
    · intro e;rw [e] at eq;exact s.1.ne' eq
  rw [rootHandle,dif_pos ⟨v,inside⟩];exact Classical.choose_spec _
lemma root_top : Tendsto rootHandle atTop atTop := by
  apply tendsto_atTop.mpr;intro b
  filter_upwards [root_valid,initScale.2.1.eventually_ge_atTop (b+1)] with n h lim
  exact (show b<rootHandle n by linarith [h.1]).le
lemma one_w : ∀ᶠ n : ℕ in atTop, (1:ℝ)≤1 ∧ 1≤1*z n := by
  filter_upwards [(ztop naturalTop).eventually_ge_atTop 1] with n h using ⟨le_rfl,by simpa using h⟩
lemma near_regime_one {y : ℕ→ℝ} {C : ℝ}
    (close : ∀ᶠ n : ℕ in atTop,jinit n-C≤y n ∧ y n≤jinit n+C) : Regime (fun n:ℕ=>(n:ℝ)) y (fun _=>1) alpha0 :=
  near_regime one_pos close one_w
lemma rootScale : Lim (fun n=>D (rootHandle n)*z n/n) alpha0 :=
  (near_regime_one (C:=1) (root_valid.mono (fun n h=> ⟨h.1.le,by linarith [h.2.1]⟩))).handle

lemma step_rates {m : ℕ→ℝ} (b : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤m n ∧ m n≤n+1) :
    Tendsto m atTop atTop ∧ Lim (fun n=>m n/n) 1 ∧
    Lim (fun n=>L (m n)/L n) 1 ∧ Lim (fun n=>z (m n)/z n) 1 := by
  have cap := (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop naturalTop)
  simp only [add_zero] at cap
  have mt := tendsto_atTop_mono' atTop (b.mono (fun n h=>h.1)) naturalTop
  have ml : Lim (fun n=>m n/n) 1 := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (1:ℝ)) tendsto_const_nhds cap
    · filter_upwards [b,naturalTop.eventually_gt_atTop 0] with n h p using (one_le_div p).mpr h.1
    · filter_upwards [b,naturalTop.eventually_gt_atTop 0] with n h p
      change _≤1+1/(n:ℝ);calc
        _≤((n:ℝ)+1)/n := div_le_div_of_nonneg_right h.2 p.le
        _=_ := by field_simp
  have logD := ml.log (by norm_num)
  rw [log_one] at logD
  have logD' : Lim (fun n=>L (m n)-L n) 0 := by
    apply logD.congr'; filter_upwards [naturalTop.eventually_gt_atTop 0,mt.eventually_gt_atTop 0] with n l h using log_div h.ne' l.ne'
  have ll : Lim (fun n=>L (m n)/L n) 1 := by
    have out := (tendsto_const_nhds (x:=(1:ℝ))).add (logD'.div_atTop (tendsto_log_atTop.comp naturalTop))
    simp only [add_zero] at out;apply out.congr'
    filter_upwards [naturalTop.eventually_gt_atTop 1] with n lt
    have lp : 0<L n := log_pos lt
    change 1+(L (m n)-L n)/L n=_;field_simp [lp.ne']
  refine ⟨mt,ml,ll,?_⟩
  have sq := ll.sqrt
  simp only [sqrt_one] at sq;apply sq.congr'
  filter_upwards [mt.eventually_gt_atTop 1] with n h using sqrt_div (log_pos h).le _
lemma nextScale : Lim (fun n : ℕ=>D (rootHandle (n+1))*z n/n) alpha0 := by
  have hs := rootScale.comp (tendsto_add_atTop_nat 1)
  have rate := step_rates (m:=fun n : ℕ => (n+1:ℕ)) (Eventually.of_forall (fun n=>⟨by simp,by simp⟩))
  have res := (hs.mul rate.2.1).div rate.2.2.2 (by norm_num)
  simp only [mul_one,div_one] at res
  apply res.congr'
  filter_upwards [naturalTop.eventually_gt_atTop 0,(ztop naturalTop).eventually_gt_atTop 0,(ztop rate.1).eventually_gt_atTop 0] with n hn hz hz'
  change (D (rootHandle (n+1))*z (n+1:ℕ)/(n+1:ℕ))*((n+1:ℕ)/(n:ℝ))/(z (n+1:ℕ)/z n)=_
  have nn : (0:ℝ)<(n+1:ℕ) := by positivity
  push_cast at hz' nn ⊢
  field_simp [hn.ne',hz.ne',hz'.ne',nn.ne'] <;> ring

lemma mixed_scales {m y : ℕ→ℝ}
    (mb : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤m n ∧ m n≤n+1)
    (ys : Lim (fun n : ℕ=>D (y n)*z n/n) alpha0) : Regime m y (fun _=>1) alpha0 := by
  have rate := step_rates mb
  have h := (ys.mul rate.2.2.2).div rate.2.1 (by norm_num)
  simp only [mul_one,div_one] at h
  have yy := ys.div_atTop (ztop naturalTop)
  have ratio : Lim (fun n=>(D (y n))/(n:ℝ)) 0 := by
    apply yy.congr'; filter_upwards [naturalTop.eventually_gt_atTop 0,(ztop naturalTop).eventually_gt_atTop 0] with n hp hz
    change _/z n=_;field_simp;ring
  have positive := ys.eventually (lt_mem_nhds (show alpha0/2<alpha0 by linarith [alphaPos]))
  refine ⟨rate.1,alphaPos,h.congr' ?_,?_,1,one_pos,?_⟩
  · filter_upwards [naturalTop.eventually_gt_atTop 0,(ztop naturalTop).eventually_gt_atTop 0,rate.1.eventually_gt_atTop 0] with n hp hz mp
    change (D (y n)*z n/n)*(z (m n)/z n)/(m n/n)=_;field_simp;ring
  · have lt := (z_over_m naturalTop).eventually_lt ys alphaPos
    filter_upwards [lt,mb,ratio.eventually (gt_mem_nhds zero_lt_one),naturalTop.eventually_gt_atTop 0,(ztop naturalTop).eventually_gt_atTop 0] with n v b u p q
    have high := (div_lt_one p).mp u
    change z n/n<D (y n)*z n/n at v
    have yp := (div_lt_div_iff_of_pos_right p).mp v
    dsimp [D] at yp high
    exact ⟨by nlinarith only [yp,q],by dsimp [S];linarith [b.1],le_rfl⟩
  · filter_upwards [(ztop rate.1).eventually_ge_atTop 1] with n h using by simpa using h
end HeavyMono.First
