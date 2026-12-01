import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! Equal-weight broom heads. All comparisons use natural logarithms.
The final theorem concerns the exact broom formula of Equation (12). -/
open Set Real

noncomputable section
namespace Broom.HeadSize

def ent (x : ℝ) : ℝ := x * Real.log x
def gain (x : ℝ) : ℝ := ent x - ent (x-1)
def rate (x : ℝ) : ℝ := gain x / x
def num (n k : ℝ) : ℝ := ent n - ent k + k * Real.log 2
def den (n k : ℝ) : ℝ := (n+k)*(n-k+1)/2
/-- The objective equals the index in (12) times the positive constant ln 2. -/
def r (n k : ℝ) : ℝ := num n k / den n k
def threshold (k : ℝ) : ℝ := (gain (k+1)-Real.log 2)/k

private lemma dpos {k n : ℝ} (hk : 2 ≤ k) (hkn : k ≤ n) : 0 < den n k := by
  unfold den
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

private lemma hnum (n k : ℝ) : num (n+1) k = num n k + gain (n+1) := by
  simp only [num,gain,add_sub_cancel_right]; ring
private lemma hden (n k : ℝ) : den (n+1) k = den n k + (n+1) := by unfold den; ring
private lemma knum (n k : ℝ) : num n (k+1) = num n k - (gain (k+1)-Real.log 2) := by
  simp only [num,gain,add_sub_cancel_right]; ring
private lemma kden (n k : ℝ) : den n (k+1) = den n k - k := by unfold den; ring

private lemma rate_strictAnti : StrictAntiOn rate (Ici 2) := by
  have hd {x : ℝ} (hx : 2 ≤ x) : HasDerivAt rate (-Real.log (x-1) / x^2) x := by
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x-1 ≠ 0 := by linarith
    have hs : HasDerivAt (fun t : ℝ => t-1) 1 x := by simpa using (hasDerivAt_id x).sub_const 1
    have hg := (Real.hasDerivAt_mul_log hx0).sub ((Real.hasDerivAt_mul_log hx1).comp x hs)
    convert hg.div (hasDerivAt_id x) hx0 using 1
    dsimp [id]
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ici (2:ℝ))
    (fun x hx => (hd hx).continuousAt.continuousWithinAt)
  intro x hx
  have h : 2 ≤ x := interior_subset hx
  rw [interior_Ici] at hx
  have hint : 2 < x := hx
  rw [(hd h).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.log_pos (by linarith))) (sq_pos_of_pos (by linarith))

private lemma rate_two : rate 2 = Real.log 2 := by norm_num [rate,gain,ent]

private lemma ratio_sandwich {n k : ℝ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hin : rate (n+1) ≤ r n k) :
    rate (n+1) ≤ r (n+1) k ∧ r (n+1) k ≤ r n k := by
  have hn1 : 0 < n+1 := by linarith
  have hD := dpos hk hn
  have hD' := dpos hk (show k ≤ n+1 by linarith)
  change gain (n+1)/(n+1) ≤ num n k / den n k at hin
  have H := (div_le_div_iff₀ hn1 hD).mp hin
  constructor
  · apply (div_le_div_iff₀ hn1 hD').mpr
    rw [hden,hnum]
    nlinarith only [H]
  · apply (div_le_div_iff₀ hD' hD).mpr
    rw [hden,hnum]
    nlinarith only [H]

private lemma rate_lt_ratio {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) : rate ((n:ℝ)+1) < r n k := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  induction n, hn using Nat.le_induction with
  | base =>
    have hh : rate ((k:ℝ)+1) < rate 2 := rate_strictAnti (a := (2:ℝ)) (b := (k:ℝ)+1) (show (2:ℝ) ≤ 2 from le_rfl) (show (2:ℝ) ≤ k+1 by linarith)
      (by linarith)
    have hself : r k k = Real.log 2 := by
      have h0 : (k:ℝ) ≠ 0 := by linarith
      unfold r num den
      field_simp
    rwa [hself, ← rate_two]
  | succ n hn ih =>
    have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
    have hs := (ratio_sandwich hk' hn' ih.le).1
    have hanti : rate ((n:ℝ)+1+1) < rate ((n:ℝ)+1) :=
      rate_strictAnti (show (2:ℝ) ≤ (n:ℝ)+1 by linarith) (show (2:ℝ) ≤ (n:ℝ)+1+1 by linarith) (by linarith)
    simpa only [Nat.cast_succ] using hanti.trans_le hs

theorem ratio_antitone_in_size {k m n : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : m ≤ n) :
    r n k ≤ r m k := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hkn : k ≤ n := hm.trans hn
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hs := (ratio_sandwich hk' hn' (rate_lt_ratio hk hkn).le).2
    simpa only [Nat.cast_succ] using hs.trans ih

theorem ratio_strictAnti_in_size {k m n : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : m < n) :
    r n k < r m k := by
  apply lt_of_le_of_lt (ratio_antitone_in_size hk (m := m+1) (by omega) (by omega))
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hmr : (k:ℝ) ≤ m := by exact_mod_cast hm
  have hs := rate_lt_ratio hk hm
  have H := (div_lt_div_iff₀ (by linarith : 0 < (m:ℝ)+1) (dpos hkr hmr)).mp hs
  simp only [Nat.cast_add,Nat.cast_one]
  apply (div_lt_div_iff₀ (dpos hkr (by linarith : (k:ℝ)≤m+1)) (dpos hkr hmr)).mpr
  rw [hnum,hden]
  nlinarith only [H]

/-- Increment comparison at fixed total size. -/
theorem next_head_lt_iff {k n : ℝ} (hk : 2 ≤ k) (hn : k+1 ≤ n) :
    r n (k+1) < r n k ↔ r n k < threshold k := by
  have hk0 : 0 < k := by linarith
  have hd := dpos hk (show k ≤ n by linarith)
  have hd' := dpos (k := k+1) (by linarith) hn
  unfold r threshold
  rw [div_lt_div_iff₀ hd' hd, div_lt_div_iff₀ hd hk0, kden, knum]
  constructor <;> intro H <;> nlinarith only [H]

private lemma threshold_lower {k : ℝ} (hk : 0 < k) :
    (1 + Real.log k - Real.log 2)/k ≤ threshold k := by
  apply div_le_div_of_nonneg_right _ hk.le
  have hn : 0 < (k+1)/k := by positivity
  have H := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hn) (by linarith : 0 ≤ k+1)
  have hne : k+1 ≠ 0 := by linarith
  rw [Real.log_div hne hk.ne'] at H
  have hinv : (k+1)*(1-((k+1)/k)⁻¹)=1 := by field_simp
  rw [hinv] at H
  unfold gain ent
  rw [add_sub_cancel_right]
  linarith only [H]

private lemma large {k : ℕ} (hk : 32 ≤ k) : r (2*(k:ℝ)) k < threshold k := by
  have hk32 : (32:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith
  have hlog : 5*Real.log 2 ≤ Real.log k := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<32) hk32
    rwa [show (32:ℝ)=2^5 by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  have hc : Real.log 2 < 3/4 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)]
  have hn : 0 < 3*((k:ℝ)+1) := by positivity
  have hx : r (2*(k:ℝ)) k = (2*(Real.log k+3*Real.log 2))/(3*((k:ℝ)+1)) := by
    unfold r
    apply (div_eq_div_iff (dpos (k := (k:ℝ)) (n := 2*k) (by linarith) (by linarith)).ne' hn.ne').mpr
    unfold num den ent
    rw [Real.log_mul (by norm_num) hkp.ne']
    ring
  rw [hx]
  apply lt_of_lt_of_le _ (threshold_lower hkp)
  apply (div_lt_div_iff₀ hn hkp).mpr
  nlinarith only [mul_nonneg (show 0 ≤ (k:ℝ)+3 by linarith) (sub_nonneg.mpr hlog),
    mul_pos hkp (show 0 < 3 - 4*Real.log 2 by linarith), Real.log_pos (by norm_num : (1:ℝ)<2)]

def finiteCheck (k : ℕ) : Prop :=
  let n := 2*k+1
  let D := (n+k)*(n-k+1)
  (k+1)^((k+1)*D) > k^(k*D-2*k^2) * 2^(D+2*k^2) * n^(2*k*n)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem all_small (k : ℕ) (h0 : 2 ≤ k) (h1 : k ≤ 31) : finiteCheck k := by
  interval_cases k <;> norm_num [finiteCheck]

private lemma small {k : ℕ} (hk : 2 ≤ k) (hs : k ≤ 31) :
    r (2*(k:ℝ)+1) k < threshold k := by
  let n : ℕ := 2*k+1
  let D : ℕ := (n+k)*(n-k+1)
  have hk0 : 0 < k := by omega
  have hkn : k ≤ n := by dsimp [n]; omega
  have hDn : 2*k ≤ D := by
    dsimp [D,n]
    rw [show 2*k+1-k+1 = k+2 by omega]
    nlinarith
  have he : 2*k^2 ≤ k*D := by nlinarith [Nat.mul_le_mul_left k hDn]
  have H : k^(k*D-2*k^2) * 2^(D+2*k^2) * n^(2*k*n) < (k+1)^((k+1)*D) := all_small k hk hs
  have R : ((k:ℝ)^(k*D-2*k^2) * 2^(D+2*k^2) * (n:ℝ)^(2*k*n)) <
      ((k:ℝ)+1)^((k+1)*D) := by exact_mod_cast H
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have logH := Real.log_lt_log (by positivity) R
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at logH
  simp only [Real.log_pow, Nat.cast_sub he, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat] at logH
  have hN : (n:ℝ)=2*k+1 := by simp [n]
  have hD : (D:ℝ)=((n:ℝ)+k)*(n-k+1) := by simp [D,Nat.cast_sub hkn]
  have hden : 0 < den (2*(k:ℝ)+1) k := dpos (by exact_mod_cast hk) (by linarith)
  unfold r threshold
  apply (div_lt_div_iff₀ hden hk').mpr
  unfold num ent den gain
  simp only [add_sub_cancel_right, ent]
  rw [hD,hN] at logH
  nlinarith only [logH]

/-- Every degree strictly below half the leaves has a strictly better right neighbor. -/
theorem better_successor_below_half {n k : ℕ} (hk : 2 ≤ k) (hlt : 2*k < n) :
    r n (k+1 : ℕ) < r n k := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [Nat.cast_add,Nat.cast_one]
  apply (next_head_lt_iff hkr (by exact_mod_cast (show k+1 ≤ n by omega))).mpr
  by_cases h : 32 ≤ k
  · have hmono := ratio_antitone_in_size (n := n) (m := 2*k) hk (by omega) (by omega)
    exact hmono.trans_lt (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using large h)
  · have hmono := ratio_antitone_in_size (n := n) (m := 2*k+1) hk (by omega) (by omega)
    have hs := small hk (show k ≤ 31 by omega)
    exact hmono.trans_lt (by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hs)

/-- The equal-weight half-head observation of Figure 4A, for every minimizer and every leaf count. -/
theorem half_head_of_minimum {n k : ℕ} (hk : 2 ≤ k)
    (hmin : ∀ j : ℕ, 2 ≤ j → j ≤ n → r n k ≤ r n j) : n ≤ 2*k := by
  by_contra! bad
  exact (not_lt_of_ge (hmin (k+1) (by omega) (by omega))) (better_successor_below_half hk bad)

/-- The base-two formula printed as Equation (12) of the original preprint. -/
def paperBroomIndex (n k : ℕ) : ℝ :=
  2*((n:ℝ)*Real.logb 2 n - (k:ℝ)*Real.logb 2 k + (k:ℝ)) /
    (((n:ℝ)+k)*((n:ℝ)-k+1))

theorem paperBroomIndex_eq (n k : ℕ) :
    paperBroomIndex n k = r n k / Real.log 2 := by
  have hc : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have H : (n:ℝ)*Real.logb 2 n - (k:ℝ)*Real.logb 2 k + (k:ℝ) = num n k / Real.log 2 := by
    unfold num ent Real.logb
    field_simp
  rw [paperBroomIndex,H]
  simp only [r,den,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- For the original base-two balance formula every optimal integer head contains at least half the leaves. -/
theorem paper_half_head_of_minimum {n k : ℕ} (hk : 2 ≤ k) (_hkn : k ≤ n)
    (hmin : ∀ j : ℕ, 2 ≤ j → j ≤ n → paperBroomIndex n k ≤ paperBroomIndex n j) :
    n ≤ 2*k := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply half_head_of_minimum hk
  intro j hj hjn
  have h := hmin j hj hjn
  simpa only [paperBroomIndex_eq, div_le_div_iff_of_pos_right hc] using h

private theorem threshold_strictAnti : StrictAntiOn threshold (Ici 2) := by
  have hd {x : ℝ} (hx : 2 ≤ x) :
      HasDerivAt threshold ((Real.log 2 - Real.log (x+1))/x^2) x := by
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x+1 ≠ 0 := by linarith
    have hs : HasDerivAt (fun t : ℝ => t+1) 1 x := by simpa using (hasDerivAt_id x).add_const 1
    have hg := (((Real.hasDerivAt_mul_log hx1).comp x hs).sub (Real.hasDerivAt_mul_log hx0)).sub_const (Real.log 2)
    have hT : threshold = fun t : ℝ => ((t+1)*Real.log (t+1) - t*Real.log t - Real.log 2)/t := by
      funext t
      simp [threshold,gain,ent]
    rw [hT]
    convert hg.div (hasDerivAt_id x) hx0 using 1
    dsimp [id]
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ici (2:ℝ))
    (fun x hx => (hd hx).continuousAt.continuousWithinAt)
  intro x hx
  have h : 2 ≤ x := interior_subset hx
  rw [(hd h).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.log_lt_log (by norm_num) (by linarith)))
    (sq_pos_of_pos (by linarith))

private theorem next_head_le_iff {k n : ℝ} (hk : 2 ≤ k) (hn : k+1 ≤ n) :
    r n (k+1) ≤ r n k ↔ r n k ≤ threshold k := by
  have hk0 : 0 < k := by linarith
  have hd := dpos hk (show k ≤ n by linarith)
  have hd' := dpos (k := k+1) (by linarith) hn
  unfold r threshold
  rw [div_le_div_iff₀ hd' hd, div_le_div_iff₀ hd hk0, kden, knum]
  constructor <;> intro H <;> nlinarith only [H]

private theorem ascend_persists {n k : ℕ} (hk : 2 ≤ k) (hkn : k+2 ≤ n)
    (h : r n k ≤ r n (k+1:ℕ)) : r n (k+1:ℕ) < r n (k+2:ℕ) := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hmax : (k:ℝ)+2 ≤ n := by exact_mod_cast hkn
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h ⊢
  have hT : threshold k ≤ r n k := by simpa only [← not_lt, next_head_lt_iff hkr (show (k:ℝ)+1≤n by linarith)] using h
  have hdrop : threshold ((k:ℝ)+1) < threshold k := threshold_strictAnti hkr
    (show (2:ℝ) ≤ (k:ℝ)+1 by linarith) (by linarith)
  have HH := (next_head_le_iff (k := (k:ℝ)+1) (n := n) (by linarith) (by linarith))
  rw [show (k:ℝ)+2=k+1+1 by ring]
  exact lt_of_not_ge (fun hbad => (not_le_of_gt (hdrop.trans_le (hT.trans h))) (HH.mp hbad))

private theorem from_rise {n i j : ℕ} (hi : 2 ≤ i) (hij : i+1 ≤ j) (hjn : j ≤ n)
    (h0 : r n i ≤ r n (i+1:ℕ)) :
    r n (i+1:ℕ) ≤ r n j ∧ (j<n → r n j < r n (j+1:ℕ)) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨le_rfl, fun h => ascend_persists hi (by omega) h0⟩
  | succ j hj ih =>
    have H := ih (by omega)
    have Hs := H.2 (by omega)
    exact ⟨H.1.trans Hs.le,fun hx => ascend_persists (by omega) (by omega) Hs.le⟩

/-- Optimality among feasible integer head sizes for the unscaled index. -/
def IsOptimalHead (n k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ n ∧ ∀ j : ℕ, 2 ≤ j → j ≤ n → r n k ≤ r n j

/-- Optimality among feasible integer head sizes for the paper's base-two index. -/
def IsPaperOptimalHead (n k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ n ∧ ∀ j : ℕ, 2 ≤ j → j ≤ n → paperBroomIndex n k ≤ paperBroomIndex n j

theorem isPaperOptimalHead_iff {n k : ℕ} : IsPaperOptimalHead n k ↔ IsOptimalHead n k := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [IsPaperOptimalHead,IsOptimalHead,paperBroomIndex_eq,div_le_div_iff_of_pos_right hc]

/-- In a fixed row, two minimizing heads can differ by at most one leaf. -/
theorem paper_optima_adjacent {n i j : ℕ} (hi : IsPaperOptimalHead n i)
    (hj : IsPaperOptimalHead n j) : j ≤ i+1 := by
  obtain ⟨hi,hin,hoi⟩ := isPaperOptimalHead_iff.mp hi
  obtain ⟨hj,hjn,hoj⟩ := isPaperOptimalHead_iff.mp hj
  by_contra! bad
  have H0 := hoi (i+1) (by omega) (by omega)
  have H1 := ascend_persists hi (by omega : i+2≤n) H0
  have H2 := (from_rise (i := i+1) (j := j) (by omega) (by omega) hjn H1.le).1
  exact (not_lt_of_ge (hoj i hi hin)) (H0.trans_lt (H1.trans_le H2))

/-- Every optimum at the smaller leaf count is at most every optimum at the larger leaf count. -/
theorem paper_optima_monotone {m n i j : ℕ} (hmn : m < n)
    (hi : IsPaperOptimalHead m i) (hj : IsPaperOptimalHead n j) : i ≤ j := by
  obtain ⟨hi,him,hoi⟩ := isPaperOptimalHead_iff.mp hi
  obtain ⟨hj,hjn,hoj⟩ := isPaperOptimalHead_iff.mp hj
  by_contra! bad
  have H1 : r m (j+1:ℕ) ≤ r m j := by
    by_contra! hb
    have hh := (from_rise hj (show j+1 ≤ i by omega) him hb.le).1
    exact (not_lt_of_ge (hoi j hj (by omega))) (hb.trans_le hh)
  have hjr : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hjm : (j:ℝ)+1 ≤ m := by exact_mod_cast (show j+1≤m by omega)
  have hjn' : (j:ℝ)+1 ≤ n := by exact_mod_cast (show j+1≤n by omega)
  simp only [Nat.cast_add,Nat.cast_one] at H1
  have H2 := (next_head_le_iff hjr hjm).mp H1
  have H3 := (ratio_strictAnti_in_size (k := j) hj (by omega) hmn).trans_le H2
  have H4 := (next_head_lt_iff hjr hjn').mpr H3
  have H5 := hoj (j+1) (by omega) (by omega)
  simp only [Nat.cast_add,Nat.cast_one] at H5
  exact (not_lt_of_ge H5) H4

end Broom.HeadSize

namespace Broom.HeadSize

/-- Equality would make a positive power of k+1 divisible by k. -/
theorem no_adjacent_tie {n k : ℕ} (hk : 2 ≤ k) (hkn : k+1 ≤ n) :
    r n (k+1:ℕ) ≠ r n k := by
  intro heq
  have hrk : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hrn : (k:ℝ)+1 ≤ n := by exact_mod_cast hkn
  have hkp : (0:ℝ)<k := by linarith
  have hnp : (0:ℝ)<n := by linarith
  simp only [Nat.cast_add,Nat.cast_one] at heq
  have heq' : r n k = threshold k := by
    apply le_antisymm ((next_head_le_iff hrk hrn).mp heq.le)
    exact le_of_not_gt (fun H => ((next_head_lt_iff hrk hrn).mpr H).ne heq)
  have HE := (div_eq_div_iff (dpos hrk (show (k:ℝ)≤n by linarith)).ne' hkp.ne').mp heq'
  unfold num ent den gain at HE
  simp only [add_sub_cancel_right,ent] at HE
  let D := (n+k)*(n-k+1)
  have hDpos : 2*k < D := by
    have H : n+k ≤ D := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hexp : 2*k^2 < k*D := by nlinarith [Nat.mul_lt_mul_of_pos_left hDpos (by omega : 0<k)]
  have hDR : (D:ℝ) = ((n:ℝ)+k)*(n-k+1) := by simp [D,Nat.cast_sub (by omega : k≤n)]
  have HR : ((k:ℝ)+1)^((k+1)*D) =
      (k:ℝ)^(k*D-2*k^2) * 2^(D+2*k^2) * (n:ℝ)^(2*k*n) := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_sub hexp.le, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_one, Nat.cast_ofNat, hDR]
    nlinarith only [HE]
  have HN : (k+1)^((k+1)*D) =
      k^(k*D-2*k^2) * 2^(D+2*k^2) * n^(2*k*n) := by exact_mod_cast HR
  have hc : Nat.Coprime k (k+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  have hdiv : k ∣ (k+1)^((k+1)*D) := by
    rw [HN]
    exact ((dvd_pow_self k (Nat.sub_ne_zero_of_lt hexp)).mul_right _).mul_right _
  have hone : k = 1 := Nat.eq_one_of_dvd_coprimes (hc.pow_right ((k+1)*D)) dvd_rfl hdiv
  omega

/-- The paper's integer head optimization has a unique solution at every feasible leaf count. -/
theorem paper_optimum_existsUnique {n : ℕ} (hn : 2 ≤ n) :
    ∃! k : ℕ, IsPaperOptimalHead n k := by
  classical
  let S := Finset.Icc 2 n
  have h2 : 2 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl,hn⟩
  obtain ⟨k,hkS,Hk⟩ := Finset.exists_min_image S (paperBroomIndex n) ⟨2,h2⟩
  obtain ⟨hk,hkn⟩ := Finset.mem_Icc.mp hkS
  have hko : IsPaperOptimalHead n k := ⟨hk,hkn,fun j hj hjn => Hk j (Finset.mem_Icc.mpr ⟨hj,hjn⟩)⟩
  refine ⟨k,hko,?_⟩
  intro j hjo
  have d1 := paper_optima_adjacent hko hjo
  have d2 := paper_optima_adjacent hjo hko
  obtain ⟨hj,hjn,Hj⟩ := isPaperOptimalHead_iff.mp hjo
  obtain ⟨_,_,Hk'⟩ := isPaperOptimalHead_iff.mp hko
  have heq := le_antisymm (Hj k hk hkn) (Hk' j hj hjn)
  rcases lt_trichotomy j k with h | h | h
  · have hsucc : k = j+1 := by omega
    subst k
    exact False.elim ((no_adjacent_tie hj hkn) heq.symm)
  · exact h
  · have hsucc : j = k+1 := by omega
    subst j
    exact False.elim ((no_adjacent_tie hk hjn) heq)

end Broom.HeadSize
#print axioms Broom.HeadSize.paper_half_head_of_minimum
#print axioms Broom.HeadSize.paper_optima_adjacent
#print axioms Broom.HeadSize.paper_optima_monotone
#print axioms Broom.HeadSize.paper_optimum_existsUnique
