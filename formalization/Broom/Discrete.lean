import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

namespace Broom

open scoped BigOperators

/-- Strictly decreasing forward differences on the positive integers up to `K`. -/
def StrictSlopeOn (L : ℕ → ℝ) (K : ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → j < K → L (j + 1) - L j < L (i + 1) - L i

/-- Accumulating two positive excesses in one part lowers the objective strictly. -/
private theorem merge_pair (L : ℕ → ℝ) {K : ℕ} (hL : StrictSlopeOn L K)
    (a b : ℕ) (hK : a + b + 1 ≤ K) :
    L (a + b + 1) + L 1 ≤ L (a + 1) + L (b + 1) ∧
    (0 < a → 0 < b → L (a + b + 1) + L 1 < L (a + 1) + L (b + 1)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases ha : a = 0
    · subst a
      simp [add_comm]
    · have hprev := (ih (by omega)).1
      have hs := hL (b + 1) (a + b + 1) (by omega) (by omega) (by omega)
      have hlt : L (a + b.succ + 1) + L 1 < L (a + 1) + L (b.succ + 1) := by
        change L (a + b + 1 + 1) + L 1 < L (a + 1) + L (b + 1 + 1)
        linarith
      exact ⟨le_of_lt hlt, fun _ _ => hlt⟩

private theorem merge_finset {ι : Type*} [DecidableEq ι] (L : ℕ → ℝ) {K : ℕ}
    (hL : StrictSlopeOn L K) (e : ι → ℕ) (t : Finset ι)
    (hK : (∑ i ∈ t, e i) + 1 ≤ K) :
    L ((∑ i ∈ t, e i) + 1) - L 1 ≤ ∑ i ∈ t, (L (e i + 1) - L 1) ∧
    (L ((∑ i ∈ t, e i) + 1) - L 1 = (∑ i ∈ t, (L (e i + 1) - L 1)) →
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → e i = 0 ∨ e j = 0) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha] at hK ⊢
    have ht := ih (by omega)
    have hp := merge_pair L hL (e a) (∑ k ∈ t, e k) hK
    constructor
    · linarith [ht.1, hp.1]
    · intro heq
      have htight : L ((∑ k ∈ t, e k) + 1) - L 1 =
          ∑ k ∈ t, (L (e k + 1) - L 1) := by linarith [ht.1, hp.1]
      have hsplit : e a = 0 ∨ (∑ k ∈ t, e k) = 0 := by
        by_contra! h
        have hstrict := hp.2 (by omega) (by omega)
        linarith [ht.1]
      have hcross (j : ι) (hj : j ∈ t) : e a = 0 ∨ e j = 0 := by
        rcases hsplit with he | he
        · exact Or.inl he
        · have hbound : e j ≤ ∑ k ∈ t, e k :=
            Finset.single_le_sum (fun k _ => Nat.zero_le (e k)) hj
          exact Or.inr (by omega)
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hit
      · rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact (hij rfl).elim
        · exact hcross _ hjt
      · rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact (hcross _ hit).symm
        · exact ht.2 htight _ hit _ hjt hij

/-- Fixed arity; maximal admissible child size may be smaller than the total. -/
theorem fin_partition_bounded (L : ℕ → ℝ) {d K : ℕ} (hd : 2 ≤ d)
    (s : Fin d → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hK : (∑ i, s i) - d + 1 ≤ K) (hL : StrictSlopeOn L K) :
    ((d - 1 : ℕ) : ℝ) * L 1 + L ((∑ i, s i) - d + 1) ≤ (∑ i, L (s i)) ∧
    ((∑ i, L (s i)) = ((d - 1 : ℕ) : ℝ) * L 1 + L ((∑ i, s i) - d + 1) →
      ∃ j : Fin d, ∀ i, i ≠ j → s i = 1) := by
  classical
  let e (i : Fin d) := s i - 1
  have he (i : Fin d) : e i + 1 = s i := by dsimp [e]; have := hs i; omega
  have hsum : (∑ i, s i) = (∑ i, e i) + d := by
    calc
      (∑ i, s i) = ∑ i, (e i + 1) := Finset.sum_congr rfl (fun i _ => (he i).symm)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hidx : (∑ i, s i) - d = ∑ i, e i := by omega
  rw [hidx] at hK ⊢
  have hm := merge_finset L hL e Finset.univ hK
  have hshift : (∑ i, (L (e i + 1) - L 1)) = (∑ i, L (s i)) - (d : ℝ) * L 1 := by
    simp [he, Finset.sum_sub_distrib]
  rw [hshift] at hm
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hcast]
  constructor
  · linarith [hm.1]
  · intro hEq
    have htight : L ((∑ i, e i) + 1) - L 1 = (∑ i, L (s i)) - (d : ℝ) * L 1 := by
      linarith
    by_cases hn : ∃ j : Fin d, e j ≠ 0
    · obtain ⟨j, hj⟩ := hn
      refine ⟨j, fun i hij => ?_⟩
      have hzero := (hm.2 htight i (Finset.mem_univ i) j (Finset.mem_univ j) hij).resolve_right hj
      simpa [hzero] using (he i).symm
    · refine ⟨⟨0, by omega⟩, fun i _ => ?_⟩
      have hzero : e i = 0 := by by_contra h; exact hn ⟨i, h⟩
      simpa [hzero] using (he i).symm

/-- A fixed-arity partition minimizes a strictly concave sum at an endpoint. -/
theorem fin_partition (L : ℕ → ℝ) {d : ℕ} (hd : 2 ≤ d) (s : Fin d → ℕ)
    (hs : ∀ i, 1 ≤ s i) (hL : StrictSlopeOn L (∑ i, s i)) :
    ((d - 1 : ℕ) : ℝ) * L 1 + L ((∑ i, s i) - d + 1) ≤ (∑ i, L (s i)) ∧
    ((∑ i, L (s i)) = ((d - 1 : ℕ) : ℝ) * L 1 + L ((∑ i, s i) - d + 1) →
      ∃ j : Fin d, ∀ i, i ≠ j → s i = 1) := by
  apply fin_partition_bounded L hd s hs _ hL
  have hge : d ≤ ∑ i, s i := by
    calc
      d = ∑ _i : Fin d, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hs i)
  omega

/-- List form, including arity one. An extremizer has all entries except possibly
one equal to one. -/
theorem fixedDegree_partition (L : ℕ → ℝ) (xs : List ℕ) (K : ℕ)
    (hpos : ∀ x ∈ xs, 0 < x) (hne : xs ≠ []) (hK : xs.sum - xs.length + 1 ≤ K)
    (hL : StrictSlopeOn L K) :
    ((xs.length - 1 : ℕ) : ℝ) * L 1 + L (xs.sum - xs.length + 1) ≤ (xs.map L).sum ∧
    ((xs.map L).sum = ((xs.length - 1 : ℕ) : ℝ) * L 1 + L (xs.sum - xs.length + 1) →
      ∃ j : Fin xs.length, ∀ i : Fin xs.length, i ≠ j → xs[i.val] = 1) := by
  classical
  by_cases hd : 2 ≤ xs.length
  · let s (i : Fin xs.length) := xs[i.val]
    have hs (i : Fin xs.length) : 1 ≤ s i := hpos _ (List.getElem_mem i.isLt)
    have hsum : (∑ i, s i) = xs.sum := Fin.sum_univ_getElem xs
    have hmap : (∑ i, L (s i)) = (xs.map L).sum := Fin.sum_univ_fun_getElem xs L
    simpa only [hsum, hmap, s] using (fin_partition_bounded L hd s hs (by rwa [hsum]) hL)
  · cases xs with
    | nil => exact (hne rfl).elim
    | cons a xs =>
      cases xs with
      | nil =>
        have ha := hpos a (by simp)
        have haa : a - 1 + 1 = a := by omega
        constructor
        · simp [haa]
        · intro _
          refine ⟨⟨0, by simp⟩, fun i hi => ?_⟩
          apply False.elim
          apply hi
          apply Fin.ext
          have hindex := i.isLt
          simp only [List.length_singleton] at hindex
          simp only [Fin.val_mk]
          omega
      | cons b ys => simp only [List.length_cons] at hd; omega

end Broom
