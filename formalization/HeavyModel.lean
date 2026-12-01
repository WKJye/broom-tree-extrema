import WeightedBroom
import Mathlib.Analysis.Convex.Slope

/-! Single-heavy brooms: actual entropy, exact candidate formula and a finite
bound beyond which the two-leaf head beats all other brooms. -/
noncomputable section
open Real Set
namespace WeightedBroom
namespace Heavy

def oneW : Weight := ⟨1, zero_lt_one⟩
def leaves (w : Weight) : ℕ → List Weight
  | 0 => [w]
  | n+1 => oneW :: leaves w n

@[simp] theorem length_leaves (w : Weight) (n : ℕ) : (leaves w n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leaves, ih]

@[simp] theorem mass_leaves (w : Weight) (n : ℕ) : mass (leaves w n)=w.val+n := by
  induction n with
  | zero => simp [leaves]
  | succ n ih => simp [leaves, oneW, ih]; ring

@[simp] theorem ent_leaves (w : Weight) (n : ℕ) : ent (leaves w n)=h (w.val+n)-h w.val := by
  have v : leavesH (leaves w n)=h w.val := by
    induction n with
    | zero => simp [leaves]
    | succ n ih => simp [leaves, oneW, ih, h]
  simp [ent, v]

@[simp] theorem drop_leaves (w : Weight) (t s : ℕ) :
    (leaves w (t+s)).drop t=leaves w s := by
  induction t with
  | zero => simp
  | succ t ih => simpa only [Nat.succ_add, leaves, List.drop_succ_cons] using ih

def H (w x : ℝ) := h (w+x)-h w
def a (s : ℝ) := 1-Real.log 2/Real.log (s+1)
def denom (w m s : ℝ) := (m-s+1)*(w+(m+s)/2)
def candidate (w m s : ℝ) := (H w m - a s * H w s) / denom w m s

theorem single_heavy_den (w : Weight) (t s : ℕ) :
    den t (leaves w (t+s)) = denom w.val (t+s) s := by
  induction t with
  | zero => simp [den, denom]
  | succ t ih =>
    rw [Nat.succ_add, leaves, den]
    change mass (leaves w ((t+s)+1)) + den t (leaves w (t+s)) = _
    rw [mass_leaves, ih]
    simp [denom]; ring

/-- Exact ratio of the sums of the local entropy numerators and local weights.
s counts ordinary leaves in the terminal head, t counts handle leaves. -/
theorem candidate_is_node_score (w : Weight) (t s : ℕ) (hs : 1 ≤ s) :
    Real.log 2 * (nodeNum t (leaves w (t+s)) / den t (leaves w (t+s))) =
    candidate w.val (t+s) s := by
  have hh : (leaves w (t+s)).length = t+(s+1) := by rw [length_leaves]; omega
  rw [telescope t (s+1) _ hh, single_heavy_den, num, drop_leaves, ent_leaves, ent_leaves]
  unfold candidate a H
  push_cast
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hh' : Real.log ((s:ℝ)+1) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1<s+1 by omega))).ne'
  rw [← mul_div_assoc]
  congr 1
  field_simp
  ring

theorem meanH_mono {w x y : ℝ} (hw : 0<w) (hx : 0<x) (hxy : x≤y) :
    H w x / x ≤ H w y / y := by
  have h1 : w ∈ Ici (0:ℝ) := hw.le
  have h2 : w+x ∈ Ici (0:ℝ) := (add_pos hw hx).le
  have h3 : w+y ∈ Ici (0:ℝ) := by change 0≤w+y; linarith
  have hh := Real.convexOn_mul_log.secant_mono h1 h2 h3
    (by linarith : w+x ≠ w) (by linarith : w+y ≠ w) (by linarith : w+x≤w+y)
  simpa [H, h] using hh

theorem H_pos {w : ℝ} (hw : 1≤w) {s : ℕ} (hs : 1≤s) : 0<H w s := by
  have hp : 0<w := by linarith
  let v : Weight := ⟨w,hp⟩
  have hh := ent_pos (l := leaves v s) (by rw [length_leaves]; omega)
  simpa [H, v] using hh

theorem mul_log_two_gt (s : ℕ) (hs : 2≤s) : Real.log ((s:ℝ)+1) < s*Real.log 2 := by
  have lt : s+1 < 2^s := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]; omega
  have hp : 0 < (s:ℝ)+1 := by positivity
  have hr : (s:ℝ)+1 < (2:ℝ)^s := by exact_mod_cast lt
  have eq := Real.strictMonoOn_log hp (pow_pos (by norm_num : (0:ℝ)<2) s) hr
  simpa only [Real.log_pow] using eq

theorem head_gap {s : ℕ} (hs : 2≤s) : 0 < ((s:ℝ)-1)-(s:ℝ)*a s := by
  have hlog : 0<Real.log ((s:ℝ)+1) := Real.log_pos (by exact_mod_cast (show 1<s+1 by omega))
  have hcmp := mul_log_two_gt s hs
  have tmp : 1 < s*(Real.log 2/Real.log ((s:ℝ)+1)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hlog]; linarith
  unfold a; linarith

/-- An explicit, possibly nonoptimal upper bound on the weight needed to
defeat one specified competing head. -/
def bound (m s : ℕ) : ℝ :=
    ((s:ℝ)*a s*((m:ℝ)+1)/2) / (((s:ℝ)-1)-(s:ℝ)*a s)

theorem beat_competitor {m s : ℕ} (hs : 2≤s) (hm : s≤m) {w : ℝ}
    (hw : 1≤w) (hb : bound m s<w) : candidate w m 1 < candidate w m s := by
  have hw0 : 0<w := by linarith
  have sp : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hsm : (s:ℝ)≤m := by exact_mod_cast hm
  have hs2 : (2:ℝ)≤s := by exact_mod_cast hs
  have DD : 0 < denom w m s := by
    unfold denom; apply mul_pos <;> linarith
  have DC : 0 < denom w m 1 := by
    unfold denom; apply mul_pos <;> linarith
  have hc : a 1 = 0 := by
    norm_num [a, (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  unfold candidate
  rw [hc, zero_mul, sub_zero, div_lt_div_iff₀ DC DD]
  have bounds := (div_lt_iff₀ (head_gap hs)).mp hb
  have hmult : (s:ℝ)*a s*(w+(m+1)/2) < ((s:ℝ)-1)*(w+s/2) := by
    nlinarith only [bounds, mul_nonneg (by linarith : 0≤(s:ℝ)-1) sp.le]
  have zz := (div_le_div_iff₀ sp mp).mp (meanH_mono (w:=w) hw0 sp hsm)
  have hp : 0<H w s := H_pos hw (by omega)
  have p0 : 0 < (s:ℝ)-1 := by linarith
  have c0 : 0 < ((s:ℝ)-1)*(w+s/2) := mul_pos p0 (by linarith)
  have mulgap := mul_lt_mul_of_pos_left hmult (mul_pos mp hp)
  have mulmean := mul_le_mul_of_nonneg_right zz c0.le
  have finish : (s:ℝ)*(H w m*denom w m s) < (s:ℝ)*((H w m-a s*H w s)*denom w m 1) := by
    unfold denom
    nlinarith only [mulgap, mulmean]
  exact (mul_lt_mul_left sp).mp finish

/-- For each finite leaf count, one weight bound works simultaneously for
every admissible non-caterpillar head of that leaf set. -/
theorem eventually_unique_two_head (m : ℕ) :
    ∃ w₀ : ℝ, ∀ {w : ℝ}, w₀ ≤ w → ∀ s : ℕ, 2≤s → s≤m →
      candidate w m 1 < candidate w m s := by
  let C := ∑ s ∈ Finset.range (m+1), |bound m s|
  refine ⟨C+1, ?_⟩
  intro w hw s hs hm
  have C0 : 0≤C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have le : |bound m s| ≤ C := Finset.single_le_sum (fun j _ => abs_nonneg (bound m j))
    (show s ∈ Finset.range (m+1) from Finset.mem_range.mpr (by omega))
  exact beat_competitor hs hm (by linarith) (by linarith [le_abs_self (bound m s)])

end Heavy
end WeightedBroom
