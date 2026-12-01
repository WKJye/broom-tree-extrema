import RootMoves
import Broom.Unordered

open Real BigOperators Finset
namespace WeightedBroom.Marked
noncomputable section
open Structure
/-- At a branch the child containing the sole marked leaf is distinguished.
All other children are unrestricted unit-weight trees. Reordering siblings
changes neither sums nor the class of unlabeled candidates. -/
inductive Tree where
  | leaf
  | node (q : ℕ) (marked : Tree) (ordinary : Fin (q+1) → Broom.Tree)

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .node _ t c => t.leaves + ∑ i, (c i).leaves

def block (w : ℝ) (b q : ℕ) (s : Fin (q+1) → ℕ) : ℝ :=
  (h (M w (b+∑ i,s i)) - h (M w b) - ∑ i,h (s i)) / log ((q:ℝ)+2)

def Tree.A (w : ℝ) : Tree → ℝ
  | .leaf => 0
  | .node q t c => block w t.leaves q (fun i => (c i).leaves) + t.A w + ∑ i, (c i).A

def Tree.B (w : ℝ) : Tree → ℝ
  | .leaf => 0
  | .node q t c => M w (t.leaves + ∑ i, (c i).leaves) + t.B w + ∑ i, (c i).B

def Tree.J (w : ℝ) (t : Tree) := t.A w / t.B w

/-- Ends with a star containing the marked leaf, reached along a binary handle. -/
def Tree.deepBroom : Tree → Prop
  | .leaf => True
  | .node q t c => (∀ i, c i = .leaf) ∧ (t = .leaf ∨ (q=0 ∧ t.deepBroom))

theorem leaves_pos (t : Tree) : 1 ≤ t.leaves := by
  induction t with
  | leaf => rfl
  | node q t c ih => exact Nat.le_add_right_of_le ih
theorem leaves_leaf_iff (t : Tree) : t.leaves=1 ↔ t=.leaf := by
  cases t with
  | leaf => simp [Tree.leaves]
  | node q t c =>
    have h := Broom.Tree.arity_le_sum (fun i => (c i).one_le_leaves)
    have h' := leaves_pos t
    constructor
    · intro eq; change t.leaves+∑ i,(c i).leaves=1 at eq; omega
    · intro eq; cases eq

private def weights (w : ℝ) (b q : ℕ) (s : Fin (q+1) → ℕ) : Fin (q+2) → ℝ :=
  Fin.cases (M w b) (fun i => (s i:ℝ))
private theorem sumWeights (w : ℝ) (b q : ℕ) (s : Fin (q+1) → ℕ) :
    ∑ i,weights w b q s i = M w (b + ∑ i,s i) := by
  rw [Fin.sum_univ_succ]; simp [weights,M]; ring
private theorem sumH (w : ℝ) (b q : ℕ) (s : Fin (q+1) → ℕ) :
    (∑ i,h (weights w b q s i)) = h (M w b)+∑ i,h (s i) := by
  rw [Fin.sum_univ_succ]; simp [weights]

/-- Telescoped normalized Shannon numerator equals the sum of the local
-p log_d p contributions times total mass, for arbitrary positive child masses. -/
theorem entropy_identity {d : ℕ} (hd : 2≤d) (y : Fin d → ℝ) (hy : ∀ i, 0<y i) :
    (h (∑ i,y i) - ∑ i,h (y i))/log d =
      (∑ i,y i) * ∑ i, -(y i/(∑ j,y j) * Real.logb d (y i/(∑ j,y j))) := by
  let S := ∑ i,y i
  have hS : 0 < S := (hy ⟨0,by omega⟩).trans_le (single_le_sum (fun j _ => (hy j).le) (mem_univ _))
  have hl : 0 < log (d:ℝ) := log_pos (by exact_mod_cast (show 1<d by omega))
  change (h S - ∑ i,h (y i))/log d = S * ∑ i, -(y i/S*Real.logb d (y i/S))
  rw [mul_sum]
  have term (i) : S* -(y i / S*Real.logb d (y i/S)) = (y i*log S-h (y i))/log d := by
    rw [Real.logb,log_div (hy i).ne' hS.ne',h]
    field_simp; ring
  simp_rw [term]; rw [← sum_div, sum_sub_distrib, ← sum_mul]; rfl

private theorem local_bounds {d : ℕ} (hd : 2≤d) (y : Fin d → ℝ) (hy : ∀ i, 0<y i) :
    let S := ∑ i,y i
    0 < (h S - ∑ i,h (y i))/log d ∧ (h S-∑ i,h (y i))/log d ≤ S := by
  let S := ∑ i,y i
  have hd' : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hl : 0 < log (d:ℝ) := log_pos (by exact_mod_cast (show 1<d by omega))
  have yi (i : Fin d) : y i < S := by
    have hc : (univ.erase i : Finset (Fin d)).Nonempty := by
      apply card_pos.mp
      simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
    obtain ⟨j,hj⟩ := hc
    have hsum := (hy j).trans_le (single_le_sum (fun k _ => (hy k).le) hj)
    dsimp [S]; rw [← univ.add_sum_erase _ (mem_univ i)]
    linarith
  have hS := (hy ⟨0,by omega⟩).trans (yi _)
  change 0 < (h S-∑ i,h (y i))/log d ∧ (h S-∑ i,h (y i))/log d ≤ S
  constructor
  · apply div_pos _ hl; apply sub_pos.mpr
    calc
      _ < ∑ i, y i * log S := sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
        (log_le_log (hy i) (yi i).le) (hy i).le)
        ⟨⟨0,by omega⟩,mem_univ _,mul_lt_mul_of_pos_left (log_lt_log (hy _) (yi _)) (hy _)⟩
      _ = _ := by rw [← sum_mul]; rfl
  · apply (div_le_iff₀ hl).2
    have term (i) : y i*log S-h (y i)-y i*log d ≤ S/d-y i := by
      have hp : 0 < (d:ℝ)*y i := mul_pos hd' (hy i)
      have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hS hp)) (hy i).le
      rw [log_div hS.ne' hp.ne',log_mul hd'.ne' (hy i).ne'] at hh
      have eq : y i*(S/(d*y i)-1)=S/d-y i := by field_simp; ring
      rw [eq] at hh; unfold h; linarith
    have hh := sum_le_sum (s:=univ) (fun i _ => term i)
    simp only [sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hh
    change S*log S - _ - S*log d ≤ d*(S/d)-S at hh
    rw [show (d:ℝ)*(S/d)=S by field_simp] at hh
    unfold h at *; linarith

private theorem block_bounds {w : ℝ} (hw : 1≤w) {b q : ℕ} (hb : 1≤b)
    (s : Fin (q+1) → ℕ) (hs : ∀ i, 1≤s i) : 0 < block w b q s ∧ block w b q s ≤ M w (b+∑ i,s i) := by
  have hy (i) : 0 < weights w b q s i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change 0 < w+b-1
      have hb' : (1:ℝ)≤b := by exact_mod_cast hb
      linarith
    · change 0 < (s j : ℝ); exact_mod_cast (show 0<s j by have:=hs j; omega)
  have hh := local_bounds (by omega : 2≤q+2) _ hy
  dsimp only at hh
  rw [sumWeights,sumH] at hh
  simpa only [block, Nat.cast_add, Nat.cast_ofNat, sub_add_eq_sub_sub] using hh

theorem B_nonneg {w : ℝ} (hw : 1≤w) (t : Tree) : 0≤t.B w := by
  induction t with
  | leaf => rfl
  | node q t c ih =>
    have h := sum_nonneg (s:=univ) (fun i _ => (c i).B_nonneg)
    change 0≤M w _ + t.B w + _; unfold M
    linarith [Nat.cast_nonneg (α:=ℝ) (t.leaves+∑ i,(c i).leaves)]
theorem B_pos {w : ℝ} (hw : 1≤w) (t : Tree) (ht : 2≤t.leaves) : 0<t.B w := by
  cases t with
  | leaf => contradiction
  | node q t c =>
    have ht' : (2:ℝ)≤(↑(t.leaves+∑ i,(c i).leaves):ℝ) := by exact_mod_cast ht
    have h := sum_nonneg (s:=univ) (fun i _ => (c i).B_nonneg)
    change 0<M w _ + t.B w + _; unfold M; linarith [B_nonneg hw t]
theorem A_nonneg {w : ℝ} (hw : 1≤w) (t : Tree) : 0≤t.A w := by
  induction t with
  | leaf => rfl
  | node q t c ih =>
    exact add_nonneg (add_nonneg (block_bounds hw (leaves_pos t) _ (fun i => (c i).one_le_leaves)).1.le ih)
      (sum_nonneg (fun i _ => (c i).A_nonneg))
theorem A_pos {w : ℝ} (hw : 1≤w) (t : Tree) (ht : 2≤t.leaves) : 0<t.A w := by
  cases t with
  | leaf => contradiction
  | node q t c =>
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (block_bounds hw (leaves_pos t) _ (fun i => (c i).one_le_leaves)).1 (A_nonneg hw t))
      (sum_nonneg (fun i _ => (c i).A_nonneg))

def bush (k : ℕ) := Tree.node k .leaf (fun _ => .leaf)
def peel (t : Tree) := Tree.node 0 t (fun _ => .leaf)
@[simp] theorem bush_size (k : ℕ) : (bush k).leaves=k+2 := by simp [bush, Tree.leaves]; omega
@[simp] theorem peel_size (t : Tree) : (peel t).leaves=t.leaves+1 := by simp [peel,Tree.leaves]
theorem bush_small (w : ℝ) (hw : 1≤w) (k : ℕ) : (bush k).J w ≤ 1 := by
  have hh := (block_bounds hw (by decide : 1≤1) (fun _ : Fin (k+1) => 1) (fun _ => le_rfl)).2
  apply (div_le_iff₀ (B_pos hw (bush k) (by simp))).2
  simpa only [bush,Tree.A,Tree.B,Tree.leaves,Broom.Tree.leaves_leaf,Broom.Tree.A_leaf,
    Broom.Tree.B_leaf,sum_const_zero,add_zero,one_mul] using hh

private theorem bush_cost (w r : ℝ) (k : ℕ) :
    (bush k).A w - r*(bush k).B w = star w r (k+2) := by
  simp [bush,Tree.A,Tree.B,Tree.leaves,block,Structure.star,M,h]; ring_nf

private theorem peel_cost (w r : ℝ) (t : Tree) :
    (peel t).A w - r*(peel t).B w = t.A w-r*t.B w + step w r (t.leaves+1) := by
  simp [peel,Tree.A,Tree.B,Tree.leaves,block,step,g,M,h]; ring_nf

theorem attain (w r : ℝ) {n : ℕ} (hn : 1≤n) :
    ∃ t : Tree, t.leaves=n ∧ t.deepBroom ∧ t.A w - r*t.B w = V w r n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n; exact ⟨.leaf,rfl,True.intro,by simp [Tree.A,Tree.B,V]⟩
    rcases ih h with ⟨t,ht,hb,hv⟩
    rw [V_rec w r (by omega : 2≤n+1),Nat.add_sub_cancel]
    rcases le_total (star w r (n+1)) (V w r n+step w r (n+1)) with hle|hle
    · rw [min_eq_left hle]
      have he : n-1+2=n+1 := by omega
      exact ⟨bush (n-1),(bush_size _).trans he,⟨fun _ => rfl,Or.inl rfl⟩,
        (bush_cost w r (n-1)).trans (congrArg _ he)⟩
    · rw [min_eq_right hle]
      refine ⟨peel t,by rw [peel_size,ht],⟨fun _ => rfl,Or.inr ⟨rfl,hb⟩⟩,?_⟩
      rw [peel_cost,ht,hv]

open private Broom.root_certificate from Broom.Optimization in
private theorem ordinary (r : ℝ) (hr : r≤1) (t : Broom.Tree) :
    V 1 r t.leaves ≤ t.A-r*t.B := by
  have cert : Broom.Certificate r (Broom.value r) := by
    refine ⟨rfl, fun hd s hs => (Broom.root_certificate r hr hd s hs).1,
      fun hd s hs => (Broom.root_certificate r hr hd s hs).2, Broom.attain_of_rec rfl ?_⟩
    intro m hm
    simpa only [Broom.starValue,Broom.step,add_sub_assoc] using Broom.value_rec r hm
  rw [value_one]
  exact (Broom.certificate_bounds cert t).1

def NodeRule (w r : ℝ) : Prop := ∀ (q b : ℕ), 1≤b → ∀ s : Fin (q+1)→ℕ,
  (∀ i,1≤s i) →
  let n := b+∑ i,s i
  let v := V w r b+(∑ i,V 1 r (s i))+block w b q s-r*M w n
  V w r n ≤ v ∧ (V w r n = v → (∀ i,s i=1) ∧ (b=1 ∨ q=0))

theorem linear_structure {w r : ℝ} (hr : r≤1) (rule : NodeRule w r) (t : Tree) :
    V w r t.leaves ≤ t.A w-r*t.B w ∧ (V w r t.leaves = t.A w-r*t.B w → t.deepBroom) := by
  induction t with
  | leaf => exact ⟨by simp [Tree.leaves,Tree.A,Tree.B,V],fun _ => True.intro⟩
  | node q t c ih =>
    let s := fun i => (c i).leaves
    let n := t.leaves+∑ i,s i
    let root := block w t.leaves q s
    have hn := rule q t.leaves (leaves_pos t) s (fun i => (c i).one_le_leaves)
    change V w r n ≤ V w r t.leaves + _ + root - r*M w n ∧ _ at hn
    have hsum := sum_le_sum (s := univ) (fun i _ => ordinary r hr (c i))
    have he : (Tree.node q t c).A w-r*(Tree.node q t c).B w =
        (t.A w-r*t.B w) + (∑ i, ((c i).A-r*(c i).B)) + root-r*M w n := by
      simp only [Tree.A,Tree.B,sum_sub_distrib, ←mul_sum]; change root + _ + _ - _ = _; ring
    rw [he]
    change V w r n ≤ _ ∧ (V w r n = _ → _)
    change (∑ i, V 1 r (s i)) ≤ _ at hsum
    constructor
    · linarith [ih.1,hn.1]
    · intro eq
      have nn := hn.2 (by linarith [ih.1,hn.1])
      refine ⟨fun i => (c i).eq_leaf_of_leaves_one (nn.1 i), ?_⟩
      rcases nn.2 with hh|hh
      · exact Or.inl ((leaves_leaf_iff t).mp hh)
      · exact Or.inr ⟨hh,ih.2 (by linarith [ih.1,hn.1])⟩

theorem global_of_node_rule {w : ℝ} (hw : 1<w) (rules : ∀ r : ℝ, 0<r → r≤1 → NodeRule w r)
    (t : Tree) (hn : 2≤t.leaves) (best : ∀ u : Tree, u.leaves=t.leaves → t.J w ≤ u.J w) :
    t.deepBroom := by
  let r := t.J w
  have htb := B_pos hw.le t hn
  have hr0 : 0<r := div_pos (A_pos hw.le t hn) htb
  have hi : (bush (t.leaves-2)).leaves=t.leaves := by rw [bush_size]; omega
  have hr1 := (best _ hi).trans (bush_small w hw.le _)
  obtain ⟨u,hu,_,hv⟩ := attain w r (leaves_pos t)
  have hbest : r * u.B w ≤ u.A w := (le_div_iff₀ (B_pos hw.le u (hu.symm ▸ hn))).mp (best _ hu)
  have hz : r*t.B w = t.A w := div_mul_cancel₀ _ htb.ne'
  have hc := linear_structure (w:=w) hr1 (rules r hr0 hr1) t
  apply hc.2
  change V w r t.leaves = t.A w-r*t.B w
  change V w r t.leaves ≤ t.A w-r*t.B w ∧ _ at hc
  linarith [hc.1]
end
end WeightedBroom.Marked
