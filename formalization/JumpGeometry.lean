import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace HeavyJumpGeometry
noncomputable section
set_option autoImplicit false

/-- Forward difference on the positive integers. -/
def diff (f : ℕ → ℝ) (s : ℕ) := f (s+1) - f s
/-- The intermediate cost takes its maximum at a given head. -/
def MaxAt (f : ℕ → ℝ) (m p : ℕ) :=
  1 ≤ p ∧ p ≤ m ∧ ∀ s, 1 ≤ s → s ≤ m → f s ≤ f p
/-- Decreasing successive increments of the forward differences. -/
def ThirdNegative (f : ℕ → ℝ) := ∀ i, 1 ≤ i → diff (diff (diff f)) i < 0

private lemma forward_drop {f : ℕ → ℝ} (hcur : ThirdNegative f) {a : ℕ} (ha : 1 ≤ a)
    (hbeg : 0 ≤ diff f a) (hpeak : diff f (a+1) ≤ 0) :
    ∀ j, diff f (a+2+j) < 0 ∧ diff f (a+2+j) < diff f (a+1+j) := by
  intro j
  induction j with
  | zero =>
    have hc := hcur a ha
    change (diff f (a+2)-diff f (a+1))-(diff f (a+1)-diff f a) < 0 at hc
    simp only [Nat.add_zero]
    constructor <;> linarith
  | succ j ih =>
    have hc := hcur (a+1+j) (by omega)
    change (diff f ((a+1+j)+2)-diff f ((a+1+j)+1))-
      (diff f ((a+1+j)+1)-diff f (a+1+j)) < 0 at hc
    have eq1 : a+1+j+1=a+2+j := by omega
    have eq2 : a+1+j+2=a+2+(j+1) := by omega
    rw [eq1, eq2] at hc
    have eq3 : a+1+(j+1)=a+2+j := by omega
    change diff f (a+2+(j+1)) < 0 ∧ diff f (a+2+(j+1)) < diff f (a+1+(j+1))
    rw [eq3]
    constructor <;> linarith [ih.1,ih.2]

/-- A flat first step followed by a strict drop makes each later value strictly
smaller, when the successive differences are strictly concave. -/
theorem below_after_drop {f : ℕ → ℝ} (hcur : ThirdNegative f)
    (h1 : f 1 = f 2) (h2 : f 3 < f 2) (s : ℕ) (hs : 3 ≤ s) : f s < f 2 := by
  have beg : 0 ≤ diff f 1 := by simp [diff]; linarith
  have peak : diff f (1+1) ≤ 0 := by change f 3-f 2≤0; linarith
  induction s,hs using Nat.le_induction with
  | base => exact h2
  | succ i hi ih =>
    have h := (forward_drop hcur (a:=1) (by decide) beg peak (i-3)).1
    rw [show 1+2+(i-3)=i by omega] at h
    exact lt_trans (sub_neg.mp h) ih

/-- Every pair of distinct maximizers other than the endpoint must be adjacent. -/
theorem maximizing_heads_adjacent {f : ℕ → ℝ} {m p q : ℕ} (hcur : ThirdNegative f)
    (hp : MaxAt f m p) (hq : MaxAt f m q) (hp₂ : 2 ≤ p) (hpq : p ≤ q) : q ≤ p+1 := by
  by_contra hn
  have hqm_bound := hq.2.1
  have hpm_bound := hp.2.1
  have hpm := hp.2.2
  have hqm := hq.2.2
  have ha : 1 ≤ p-1 := by omega
  have hprev := hpm (p-1) ha (by omega)
  have hnext := hpm (p+1) (by omega) (by omega)
  have hident : p-1+1=p := by omega
  have hbeg : 0 ≤ diff f (p-1) := by simpa [diff,hident] using sub_nonneg.mpr hprev
  have hpeak : diff f ((p-1)+1) ≤ 0 := by simpa [diff,hident] using sub_nonpos.mpr hnext
  have hneg := (forward_drop hcur ha hbeg hpeak (q-p-2)).1
  have hidx : p-1+2+(q-p-2) = q-1 := by omega
  have hidx' : q-1+1=q := by omega
  rw [hidx,diff,hidx'] at hneg
  have hleft := hqm (q-1) (by omega) (by omega)
  linarith

def B (m s : ℕ) (w : ℝ) := ((m:ℝ)-(s:ℝ)+1) * (w+((m:ℝ)+(s:ℝ))/2)
def score (f : ℕ → ℝ) (h w : ℝ) (m s : ℕ) := (h-f s)/B m s w
def optimal (f : ℕ → ℝ) (h w : ℝ) (m p : ℕ) :=
  1 ≤ p ∧ p ≤ m ∧ ∀ s, 1 ≤ s → s ≤ m → score f h w m p ≤ score f h w m s

private lemma B_pos {m s : ℕ} {w : ℝ} (hs : s ≤ m) (hw : 1 ≤ w) : 0 < B m s w := by
  have hc : (s:ℝ) ≤ m := by exact_mod_cast hs
  have hs0 : 0 ≤ (s:ℝ) := by positivity
  have hm0 : 0 ≤ (m:ℝ) := by positivity
  unfold B
  exact mul_pos (by linarith) (by linarith)

private lemma weighted_third (f : ℕ → ℝ) (m : ℕ) (w r : ℝ) (s : ℕ) :
    diff (diff (diff (fun i => f i+r*B m i w))) s = diff (diff (diff f)) s := by
  simp only [diff,B,Nat.cast_add,Nat.cast_one]
  ring

/-- Algebraic reduction for the actual denominator of a weighted broom, for every leaf count. -/
theorem score_optima_adjacent {f : ℕ → ℝ} {h w : ℝ} {m p q : ℕ}
    (hw : 1 ≤ w) (hcur : ThirdNegative f) (hp : optimal f h w m p)
    (hq : optimal f h w m q) (hp₂ : 2 ≤ p) (hpq : p ≤ q) : q ≤ p+1 := by
  let r := score f h w m p
  let Z := fun s => f s + r * B m s w
  have hpos (s) (hs : s ≤ m) := B_pos hs hw
  have hpEq : Z p = h := by
    dsimp [Z,r,score]
    rw [div_mul_cancel₀ _ (hpos p hp.2.1).ne']
    ring
  have up (s) (hs : 1 ≤ s) (hms : s ≤ m) : Z s ≤ h := by
    have hh := hp.2.2 s hs hms
    change r ≤ (h-f s)/B m s w at hh
    have hv := (le_div_iff₀ (hpos s hms)).mp hh
    dsimp [Z]
    linarith
  have hqeq : score f h w m q = r :=
    le_antisymm (hq.2.2 p hp.1 hp.2.1) (hp.2.2 q hq.1 hq.2.1)
  have hqEq : Z q = h := by
    dsimp only [Z]
    rw [← hqeq,score,div_mul_cancel₀ _ (hpos q hq.2.1).ne']
    ring
  apply maximizing_heads_adjacent (f:=Z) (m:=m) _ ⟨hp.1,hp.2.1,?_⟩ ⟨hq.1,hq.2.1,?_⟩ hp₂ hpq
  · intro i hi
    exact (weighted_third f m w r i).trans_lt (hcur i hi)
  · rw [hpEq]; exact up
  · rw [hqEq]; exact up

end
end HeavyJumpGeometry
