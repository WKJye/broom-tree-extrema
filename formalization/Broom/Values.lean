import Broom.Model
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ByContra

namespace Broom
noncomputable section

/-- Additional linear cost when peeling a single leaf off a binary root. -/
def step (r : ℝ) (m : ℕ) : ℝ :=
  (h m - h (m-1)) / Real.log 2 - r * m

def starValue (r : ℝ) (m : ℕ) : ℝ := m * (1-r)

/-- Optimal linear cost in the broom family. The value at zero is unused. -/
def value (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n+2 => min (starValue r (n+2)) (value r (n+1) + step r (n+2))

theorem value_rec (r : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    value r m = min (starValue r m) (value r (m-1) + step r m) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
  rfl

theorem value_two (r : ℝ) : value r 2 = 2*(1-r) := by
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [value_rec r (by decide)]
  simp [starValue, step, h, value, hn, mul_div_cancel_right₀, mul_sub, mul_comm]
  linarith

/-- Discrete concavity of the broom envelope, expressed at the three consecutive
positive arguments n, n+1 and n+2. -/
theorem value_concave (r : ℝ) (hr : r ≤ 1)
    (sc : ∀ n : ℕ, 2 ≤ n → step r n + step r (n+2) ≤ 2*step r (n+1))
    (n : ℕ) (hn : 1 ≤ n) :
    value r n + value r (n+2) ≤ 2 * value r (n+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h3 : value r 3 ≤ starValue r 3 := (value_rec r (m:=3) (by decide)) ▸ min_le_left _ _
    rw [show value r (1+1) = 2*(1-r) from value_two r]
    change 0 + value r 3 ≤ _
    simp [starValue] at h3
    linarith
  | succ n hn ih =>
    have hl : 2 ≤ n+1 := by omega
    have hm : 2 ≤ n+1+1 := by omega
    have hu : 2 ≤ n+1+2 := by omega
    by_cases H : starValue r (n+1+1) ≤ value r (n+1) + step r (n+1+1)
    · rw [value_rec r hm, Nat.add_sub_cancel, min_eq_left H]
      have L : value r (n+1) ≤ starValue r (n+1) := (value_rec r hl) ▸ min_le_left _ _
      have U : value r (n+1+2) ≤ starValue r (n+1+2) := (value_rec r hu) ▸ min_le_left _ _
      simp only [starValue, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at *
      linarith
    · rw [value_rec r hm, Nat.add_sub_cancel, min_eq_right (le_of_not_ge H)]
      have L := (value_rec r hl).le.trans (min_le_right _ _)
      have U := (value_rec r hu).le.trans (min_le_right _ _)
      have Hs := sc (n+1) hl
      simp only [Nat.add_sub_cancel] at *
      have Hidx : n+1+2-1 = n+2 := by omega
      rw [Hidx] at U
      linarith

/-- A strictly concave sequence on a finite integer interval has no interior
minimizer. Both endpoint values are permitted to tie. -/
theorem min_endpoints (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (sc : ∀ x, a < x → x < b → f (x-1) + f (x+1) < 2*f x)
    {d : ℕ} (hd : a ≤ d) (hd' : d ≤ b) :
    min (f a) (f b) ≤ f d ∧ (f d ≤ min (f a) (f b) → d=a ∨ d=b) := by
  classical
  have isEdge : ∀ k ∈ Finset.Icc a b, (∀ j ∈ Finset.Icc a b, f k ≤ f j) → k=a ∨ k=b := by
    intro k hk hkmin
    obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
    by_contra! h
    have H := sc k (by omega) (by omega)
    have left := hkmin (k-1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have right := hkmin (k+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith
  have ha : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl,hab⟩
  obtain ⟨k,hk,hkmin⟩ := Finset.exists_min_image (Finset.Icc a b) f ⟨a,ha⟩
  have hlow : ∀ j ∈ Finset.Icc a b, min (f a) (f b) ≤ f j := by
    rcases isEdge k hk hkmin with rfl | rfl
    · exact fun j hj => (min_le_left _ _).trans (hkmin j hj)
    · exact fun j hj => (min_le_right _ _).trans (hkmin j hj)
  have hdmem := Finset.mem_Icc.mpr ⟨hd,hd'⟩
  exact ⟨hlow d hdmem, fun hh => isEdge d hdmem (fun j hj => hh.trans (hlow j hj))⟩

end
end Broom
