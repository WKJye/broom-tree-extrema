import Broom.Values
import Broom.Entropy
import Broom.Discrete
import Broom.Tree

namespace Broom
open scoped BigOperators
noncomputable section

private theorem h_mid (n : ℕ) : 2 * h (n+1) < h n + h (n+2) := by
  have H := Real.strictConvexOn_mul_log.slope_strict_mono_adjacent
    (x := (n:ℝ)) (y := (n:ℝ)+1) (z := (n:ℝ)+2)
    (show (0:ℝ) ≤ n by positivity) (show (0:ℝ) ≤ (n:ℝ)+2 by positivity) (by linarith) (by linarith)
  simp only [show (n:ℝ)+2-((n:ℝ)+1)=1 by ring, show (n:ℝ)+1-n=1 by ring, div_one] at H
  simp only [h, Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith

private theorem step_mid (r : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    step r n + step r (n+2) ≤ 2 * step r (n+1) := by
  have HH := strictConcave_entropyDiff.slope_anti_adjacent (x := (n:ℝ)) (y := (n:ℝ)+1)
    (z := (n:ℝ)+2) (by change 1 < (n:ℝ); exact_mod_cast (show 1<n by omega))
    (show (1:ℝ) < n+2 by
      have hnonneg : (0:ℝ) ≤ n := by positivity
      linarith)
    (by linarith) (by linarith)
  simp only [show (n:ℝ)+2-((n:ℝ)+1)=1 by ring, show (n:ℝ)+1-n=1 by ring, div_one,
    show (n:ℝ)+1-1=n by ring, show (n:ℝ)+2-1=n+1 by ring] at HH
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [step, h, show n+2-1=n+1 by omega, show n+1-1=n by omega, Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ n by omega)]
  have hhdiv := div_le_div_of_nonneg_right HH.le hl.le
  simp only [sub_div] at hhdiv ⊢
  linarith

private theorem value_mid (r : ℝ) (hr : r ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → value r n + value r (n+2) ≤ 2 * value r (n+1) :=
  value_concave r hr (step_mid r)

private def childTerm (r : ℝ) (d k : ℕ) : ℝ := value r k - h k / Real.log d

private theorem child_slopes (r : ℝ) (hr : r ≤ 1) {d : ℕ} (hd : 2 ≤ d) (K : ℕ) :
    StrictSlopeOn (childTerm r d) K := by
  have hl : 0 < Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast (show 1<d by omega))
  have ad (n : ℕ) (hn : 1 ≤ n) :
      childTerm r d (n+2) - childTerm r d (n+1) <
      childTerm r d (n+1) - childTerm r d n := by
    have E := h_mid n
    have V := value_mid r hr n hn
    have hdiv := div_lt_div_of_pos_right E hl
    simp only [childTerm]
    rw [add_div, mul_div_assoc] at hdiv
    linarith
  intro i j hi hij _
  obtain ⟨n,rfl⟩ : ∃ n, j=i+1+n := ⟨j-(i+1),by omega⟩
  induction n with
  | zero => exact ad i hi
  | succ n ih => exact (ad (i+1+n) (by omega)).trans (ih (by omega) (by omega))

private def rootTerm (m d : ℕ) : ℝ :=
  (h m - h (m-d+1)) / Real.log d

private def rootChoice (r : ℝ) (m d : ℕ) : ℝ :=
  value r (m-d+1) + rootTerm m d - r*m

private theorem choice_mid (r : ℝ) (hr : r ≤ 1) {m x : ℕ} (hlo : 2 < x) (hhi : x < m) :
    rootChoice r m (x-1) + rootChoice r m (x+1) < 2 * rootChoice r m x := by
  have real_lt : (2:ℝ) ≤ (x:ℝ)-1 := by
    have h : (3:ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x by omega)
    linarith
  have real_hi : (x:ℝ)+1 ≤ m := by exact_mod_cast (show x+1 ≤ m by omega)
  have H := rootTerm_midpoint (m:=(m:ℝ)) (d:=(x:ℝ)) real_lt real_hi
  have hc : rootTerm m (x-1) + rootTerm m (x+1) < 2 * rootTerm m x := by
    simpa only [rootTerm,h,Nat.cast_sub (show x-1≤m by omega),Nat.cast_sub (show 1≤x by omega),
      Nat.cast_sub (show x+1≤m by omega),Nat.cast_sub (show x≤m by omega),
      Nat.cast_add,Nat.cast_one] using H
  let k := m-(x+1)+1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have V := value_mid r hr k hk
  have e1 : m-(x-1)+1=k+2 := by dsimp [k]; omega
  have e2 : m-x+1=k+1 := by dsimp [k]; omega
  change value r (m-(x-1)+1) + _ - _ + (value r k + _ - _) < 2*(value r (m-x+1) + _ - _)
  rw [e1,e2]
  linarith

private theorem endpoint_values (r : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    min (rootChoice r m 2) (rootChoice r m m) = value r m := by
  have lg : Real.log (m:ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1<m by omega)))
  have E1 : rootChoice r m m = starValue r m := by
    simp [rootChoice,rootTerm,h,value,starValue,lg,mul_sub,mul_comm]
  have E2 : rootChoice r m 2 = value r (m-1) + step r m := by
    simp [rootChoice,rootTerm,step,show m-2+1=m-1 by omega,add_sub_assoc]
  rw [E1,E2,min_comm,value_rec r hm]

private theorem root_certificate (r : ℝ) (hr : r ≤ 1) {d : ℕ}
    (hd : 2≤d) (s : Fin d → ℕ) (hs : ∀ i, 1≤s i) :
    let m := ∑ i, s i
    let score := rootCost s + (∑ i,value r (s i)) - r*m
    value r m ≤ score ∧ (value r m = score → GoodSplit s) := by
  let m := ∑ i, s i
  let score := rootCost s + (∑ i,value r (s i)) - r*m
  change value r m ≤ score ∧ (value r m = score → GoodSplit s)
  have hmd : d ≤ m := calc
    _ = ∑ _i : Fin d, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hs i)
  have hm : 2 ≤ m := by omega
  obtain ⟨hc, hcr⟩ := min_endpoints (rootChoice r m) hm (fun x hx hxm => choice_mid r hr hx hxm) hd hmd
  rw [endpoint_values r hm] at hc hcr
  obtain ⟨hl, hlr⟩ := fin_partition (childTerm r d) hd s hs (child_slopes r hr hd m)
  have h1 : childTerm r d 1 = 0 := by simp [childTerm,h,value]
  rw [h1,mul_zero,zero_add] at hl hlr
  have hsum : (∑ i,childTerm r d (s i)) =
       (∑ i,value r (s i)) - (∑ i,h (s i)) / Real.log d := by
    simp [childTerm,Finset.sum_sub_distrib,Finset.sum_div]
  have heq : score - rootChoice r m d =
       (∑ i,childTerm r d (s i)) - childTerm r d (m-d+1) := by
    rw [hsum]
    simp only [score, rootCost,rootChoice,rootTerm,childTerm,m,sub_div]
    ring
  change childTerm r d (m-d+1) ≤ _ at hl
  constructor
  · linarith
  · intro hh
    have hedges := hcr (by linarith)
    have hchildren := hlr (by change _ = childTerm r d (m-d+1); linarith)
    rcases hedges with htwo | hall
    · exact Or.inr ⟨htwo,hchildren⟩
    · left
      intro i
      by_contra h
      have hsumlt : (∑ _j : Fin d, (1:ℕ)) < ∑ j, s j :=
        Finset.sum_lt_sum (fun j _ => hs j) ⟨i,Finset.mem_univ _, by have := hs i; omega⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,mul_one] at hsumlt
      omega

theorem broom_certificates (r : ℝ) (_hr0 : 0 ≤ r) (hr : r ≤ 1) :
    ∃ v, Certificate r v := by
  refine ⟨value r, rfl, fun hd s hs => (root_certificate r hr hd s hs).1,
    fun hd s hs => (root_certificate r hr hd s hs).2, attain_of_rec rfl ?_⟩
  intro m hm
  simpa only [starValue,step,add_sub_assoc] using value_rec r hm

end
end Broom
