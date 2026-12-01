import PhaseLog
import Mathlib.Tactic

/-! Rigorous comparisons of every four-leaf topology for the four positive weight
multisets of E01. Logarithm enclosures are checked against PhaseLog.scaled_log
by kernel reduction. Labels 0,1,2,3 have weights 2,4,20,W, respectively. -/
namespace ExtensionExtrema.Four
open Real
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def scale : ℕ := 100000000
private def supported : List ℕ := [2, 3, 4, 6, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 41, 43, 45, 47, 49, 50, 51, 52, 54, 56, 70, 72, 74, 76, 8000, 8002, 8004, 8006, 8020, 8022, 8024, 8026]
private def logFloor : ℕ → ℕ
  | 2 => 69314718
  | 3 => 109861228
  | 4 => 138629436
  | 6 => 179175946
  | 20 => 299573227
  | 21 => 304452243
  | 22 => 309104245
  | 23 => 313549421
  | 24 => 317805383
  | 25 => 321887582
  | 26 => 325809653
  | 27 => 329583686
  | 29 => 336729582
  | 31 => 343398720
  | 41 => 371357206
  | 43 => 376120011
  | 45 => 380666248
  | 47 => 385014760
  | 49 => 389182029
  | 50 => 391202300
  | 51 => 393182563
  | 52 => 395124371
  | 54 => 398898404
  | 56 => 402535169
  | 70 => 424849524
  | 72 => 427666611
  | 74 => 430406509
  | 76 => 433073334
  | 8000 => 898719682
  | 8002 => 898744678
  | 8004 => 898769669
  | 8006 => 898794653
  | 8020 => 898969370
  | 8022 => 898994304
  | 8024 => 899019232
  | 8026 => 899044155
  | _ => 0

private def exponent : ℕ → ℕ
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 6 => 3
  | 20 => 5
  | 21 => 5
  | 22 => 5
  | 23 => 5
  | 24 => 5
  | 25 => 5
  | 26 => 5
  | 27 => 5
  | 29 => 5
  | 31 => 5
  | 41 => 6
  | 43 => 6
  | 45 => 6
  | 47 => 6
  | 49 => 6
  | 50 => 6
  | 51 => 6
  | 52 => 6
  | 54 => 6
  | 56 => 6
  | 70 => 7
  | 72 => 7
  | 74 => 7
  | 76 => 7
  | 8000 => 13
  | 8002 => 13
  | 8004 => 13
  | 8006 => 13
  | 8020 => 13
  | 8022 => 13
  | 8024 => 13
  | 8026 => 13
  | _ => 0

private def certificate (n : ℕ) : Bool :=
  let k := exponent n
  decide (2^k ≤ 2*n ∧ n ≤ 2^k ∧
    (logFloor n : ℤ) * BroomPhase.unit ≤ BroomPhase.leLog n 1 k * scale ∧
    BroomPhase.geLog n 1 k * scale ≤ ((logFloor n : ℤ)+1) * BroomPhase.unit)

private theorem tables_checked : supported.all certificate = true := by decide +kernel

private def lo (n : ℕ) : ℚ := (logFloor n : ℚ) / scale
private def hi (n : ℕ) : ℚ := ((logFloor n : ℚ)+1) / scale

private theorem log_interval {n : ℕ} (hn : n ∈ supported) :
    ((lo n : ℚ) : ℝ) ≤ log n ∧ log n ≤ (hi n : ℚ) := by
  have h := List.all_eq_true.mp tables_checked n hn
  simp only [certificate, decide_eq_true_eq] at h
  rcases h with ⟨h1,h2,h3,h4⟩
  have hbounds := BroomPhase.scaled_log n 1 (exponent n) (by decide)
    (by simpa using h1) (by simpa using h2)
  simp only [Nat.cast_one, div_one] at hbounds
  have hu : (0:ℝ)<BroomPhase.unit := by norm_num [BroomPhase.unit]
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have h3r : (logFloor n : ℝ) * BroomPhase.unit ≤
       (BroomPhase.leLog n 1 (exponent n) : ℝ) * scale := by exact_mod_cast h3
  have h4r : (BroomPhase.geLog n 1 (exponent n) : ℝ) * scale ≤
       ((logFloor n : ℝ) + 1) * BroomPhase.unit := by exact_mod_cast h4
  have l := mul_le_mul_of_nonneg_right hbounds.1 hs.le
  have u := mul_le_mul_of_nonneg_right hbounds.2 hs.le
  simp only [lo, hi, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]
  constructor
  · apply (div_le_iff₀ hs).mpr
    apply (mul_le_mul_right hu).mp
    calc
      _ ≤ _ := h3r
      _ ≤ _ := l
      _ = _ := by ring
  · apply (le_div_iff₀ hs).mpr
    apply (mul_le_mul_right hu).mp
    calc
      _ = _ := by rw [mul_right_comm]
      _ ≤ _ := u
      _ ≤ _ := h4r

/-- The local entropy of a branch whose children have the given (integer) masses. -/
noncomputable def localNum (d : List ℕ) : ℝ :=
    (d.sum * log d.sum - (d.map fun (n : ℕ) => (n:ℝ)*log n).sum)/log d.length

private def lowGain (d : List ℕ) : ℚ :=
    d.sum * lo d.sum - (d.map fun (n : ℕ) => (n:ℚ)*hi n).sum
private def highGain (d : List ℕ) : ℚ :=
    d.sum * hi d.sum - (d.map fun (n : ℕ) => (n:ℚ)*lo n).sum

private def denLow (d : List ℕ) := lo d.length
private def denHigh (d : List ℕ) := hi d.length
private def lower (d : List ℕ) := lowGain d / denHigh d
private def upper (d : List ℕ) := highGain d / denLow d

private def valid (d : List ℕ) : Prop :=
    d.sum ∈ supported ∧ d.length ∈ supported ∧ (∀ n ∈ d, n ∈ supported) ∧
    0 ≤ lowGain d ∧ 0 < denLow d
private instance (d : List ℕ) : Decidable (valid d) := by unfold valid; infer_instance

private theorem weighted_log_sum (d : List ℕ) (h : ∀ n ∈ d, n ∈ supported) :
    (((d.map fun (n : ℕ) => (n:ℚ)*lo n).sum : ℚ) : ℝ) ≤ (d.map fun (n : ℕ) => (n:ℝ)*log n).sum ∧
    (d.map fun (n : ℕ) => (n:ℝ)*log n).sum ≤ ((d.map fun (n : ℕ) => (n:ℚ)*hi n).sum : ℚ) := by
  induction d with
  | nil => simp
  | cons n d ih =>
    have hh := log_interval (h n (by simp))
    have ht := ih (fun n hn => h n (by simp [hn]))
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left hh.1 n.cast_nonneg) ht.1,
      add_le_add (mul_le_mul_of_nonneg_left hh.2 n.cast_nonneg) ht.2⟩

private theorem local_interval (d : List ℕ) (hd : valid d) :
    ((lower d : ℚ) : ℝ) ≤ localNum d ∧ localNum d ≤ (upper d : ℚ) := by
  obtain ⟨hs,hl,h,hn,hp⟩ := hd
  have rangeS := log_interval hs
  have rangeD := log_interval hl
  have rangeC := weighted_log_sum d h
  let gain := (d.sum : ℝ)*log d.sum - (d.map fun (n : ℕ) => (n:ℝ)*log n).sum
  have low : (lowGain d : ℝ) ≤ gain := by
    unfold lowGain gain
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    exact sub_le_sub (mul_le_mul_of_nonneg_left rangeS.1 d.sum.cast_nonneg) rangeC.2
  have high : gain ≤ (highGain d : ℝ) := by
    unfold highGain gain
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    exact sub_le_sub (mul_le_mul_of_nonneg_left rangeS.2 d.sum.cast_nonneg) rangeC.1
  have hp' : (0:ℝ) < denLow d := by exact_mod_cast hp
  have hn' : (0:ℝ) ≤ lowGain d := by exact_mod_cast hn
  have lp : 0 < log d.length := hp'.trans_le rangeD.1
  change (↑(lowGain d / denHigh d) : ℝ) ≤ gain / log d.length ∧
    gain / log d.length ≤ ↑(highGain d / denLow d)
  push_cast
  constructor
  · exact (div_le_div_of_nonneg_left hn' lp rangeD.2).trans
      (div_le_div_of_nonneg_right low lp.le)
  · exact (div_le_div_of_nonneg_right high lp.le).trans
      (div_le_div_of_nonneg_left (hn'.trans (low.trans high)) hp' rangeD.1)

inductive Shape where
  | star | cherryUnderThree | balanced | tripleUnderTwo | comb
  deriving DecidableEq, Repr, Fintype

/-- Numbers at one split are child-subtree masses; each list is one internal node.
The five shapes follow by splitting four leaves as 1+1+1+1, 1+1+2, 2+2, or 1+3
(with two possible three-leaf shapes). Repeated ordered representations are allowed. -/
def nodes (shape : Shape) (a b c d : ℕ) : List (List ℕ) :=
  match shape with
  | .star => [[a,b,c,d]]
  | .cherryUnderThree => [[a,b,c+d],[c,d]]
  | .balanced => [[a+b,c+d],[a,b],[c,d]]
  | .tripleUnderTwo => [[a,b+c+d],[b,c,d]]
  | .comb => [[a,b+c+d],[b,c+d],[c,d]]

noncomputable def score (rows : List (List ℕ)) : ℝ :=
    (rows.map localNum).sum / ((rows.map List.sum).sum : ℕ)

private theorem rows_interval (rows : List (List ℕ)) (h : ∀ d ∈ rows, valid d) :
    (((rows.map lower).sum : ℚ) : ℝ) ≤ (rows.map localNum).sum ∧
    (rows.map localNum).sum ≤ ((rows.map upper).sum : ℚ) := by
  induction rows with
  | nil => simp
  | cons d rows ih =>
    have hd := local_interval d (h d (by simp))
    have ht := ih (fun d hd => h d (by simp [hd]))
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    exact ⟨add_le_add hd.1 ht.1, add_le_add hd.2 ht.2⟩

inductive Sample where
  | w21 | w25 | w50 | w8000
  deriving DecidableEq, Repr, Fintype

def lastWeight : Sample → ℕ
  | .w21 => 21 | .w25 => 25 | .w50 => 50 | .w8000 => 8000

def weight (s : Sample) (i : Fin 4) : ℕ := ![2,4,20,lastWeight s] i

def winningShape : Sample → Shape
  | .w21 | .w50 => .comb
  | .w25 | .w8000 => .tripleUnderTwo

/-- Equalities here identify the same unordered labelled tree when deepest leaves,
or the children of the terminal triple, are permuted. -/
def isWinner (s : Sample) (shape : Shape) (i j : Fin 4) : Prop :=
    shape = winningShape s ∧ i = 0 ∧ (shape = .comb → j = 1)
instance (s : Sample) (shape : Shape) (i j : Fin 4) : Decidable (isWinner s shape i j) := by
  unfold isWinner; infer_instance

def threshold (s : Sample) : ℚ :=
  match s with
  | .w21 => 54429/100000 | .w25 => 5293/10000
  | .w50 => 4374/10000 | .w8000 => 11557/1000000

private def caseCheck (s : Sample) (shape : Shape) (i j k l : Fin 4) : Prop :=
  let rows := nodes shape (weight s i) (weight s j) (weight s k) (weight s l)
  let B := (rows.map List.sum).sum
  (∀ d ∈ rows, valid d) ∧ 0 < B ∧
  if isWinner s shape i j then (rows.map upper).sum < threshold s * (B:ℚ)
  else threshold s * (B:ℚ) < (rows.map lower).sum

private instance (s : Sample) (shape : Shape) (i j k l : Fin 4) :
    Decidable (caseCheck s shape i j k l) := by unfold caseCheck; dsimp only; infer_instance

private theorem cases_checked :
    ∀ (s : Sample) (shape : Shape) (i j k l : Fin 4),
      [i,j,k,l].Nodup → caseCheck s shape i j k l := by decide +kernel

/-- The designated unordered labelled tree scores strictly below the separating
threshold; every other candidate scores strictly above it in each experiment. -/
theorem four_leaf_separation (s : Sample) (shape : Shape) (i j k l : Fin 4)
    (hp : [i,j,k,l].Nodup) :
    let value := score (nodes shape (weight s i) (weight s j) (weight s k) (weight s l))
    (isWinner s shape i j → value < threshold s) ∧
    (¬ isWinner s shape i j → (threshold s : ℝ) < value) := by
  let rows := nodes shape (weight s i) (weight s j) (weight s k) (weight s l)
  let B := (rows.map List.sum).sum
  obtain ⟨hv,hb,hc⟩ := cases_checked s shape i j k l hp
  have bounds := rows_interval rows hv
  have pos : (0:ℝ)<B := by exact_mod_cast hb
  change (isWinner s shape i j → (rows.map localNum).sum / B < _) ∧
    (¬ isWinner s shape i j → _ < (rows.map localNum).sum / B)
  constructor
  · intro hw
    simp only [if_pos hw] at hc
    change (rows.map upper).sum < threshold s * (B:ℚ) at hc
    apply (div_lt_iff₀ pos).mpr
    apply bounds.2.trans_lt
    exact_mod_cast hc
  · intro hw
    simp only [if_neg hw] at hc
    change threshold s * (B:ℚ) < (rows.map lower).sum at hc
    apply (lt_div_iff₀ pos).mpr
    apply lt_of_lt_of_le _ bounds.1
    exact_mod_cast hc

end ExtensionExtrema.Four
