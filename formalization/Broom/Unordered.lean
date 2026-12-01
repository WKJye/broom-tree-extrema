import Broom

/-! Finite unordered rooted trees as the quotient by recursive child permutations.
Leaves carry a common weight; each internal vertex has at least two children. -/
namespace Broom
open scoped BigOperators
noncomputable section
namespace Tree

/-- An isomorphism is a bijection between the children at every internal vertex,
together with an isomorphism of each corresponding pair of subtrees. -/
inductive Isomorphic : Tree → Tree → Prop
  | leaf : Isomorphic .leaf .leaf
  | node {k : ℕ} {c d : Fin (k+2) → Tree} (e : Equiv.Perm (Fin (k+2)))
      (subtree : ∀ i, Isomorphic (c i) (d (e i))) : Isomorphic (.node k c) (.node k d)

namespace Isomorphic

protected theorem refl (t : Tree) : Isomorphic t t := by
  induction t with
  | leaf => exact .leaf
  | node k c ih => exact .node (Equiv.refl _) ih

protected theorem symm {t u : Tree} (h : Isomorphic t u) : Isomorphic u t := by
  induction h with
  | leaf => exact .leaf
  | node e sub ih => exact .node e.symm (fun j => by simpa using ih (e.symm j))

protected theorem trans {t u v : Tree} (h : Isomorphic t u) :
    Isomorphic u v → Isomorphic t v := by
  induction h generalizing v with
  | leaf => exact id
  | node e sub ih =>
    intro huv
    cases huv with
    | node e' sub' => exact .node (e.trans e') (fun i => ih i (sub' (e i)))

theorem leaves_eq {t u : Tree} (h : Isomorphic t u) : t.leaves = u.leaves := by
  induction h with
  | leaf => rfl
  | node e sub ih => exact Fintype.sum_equiv e _ _ ih

theorem leaf_iff {t u : Tree} (h : Isomorphic t u) : t = .leaf ↔ u = .leaf := by
  cases h <;> simp

private theorem broom_map {t u : Tree} (h : Isomorphic t u) : t.IsBroom → u.IsBroom := by
  induction h with
  | leaf => exact id
  | @node k c d e sub ih =>
    change ((∀ i, c i = .leaf) ∨
      (k=0 ∧ ∃ j, (c j).IsBroom ∧ ∀ i, i ≠ j → c i = .leaf)) →
      ((∀ i, d i = .leaf) ∨
      (k=0 ∧ ∃ j, (d j).IsBroom ∧ ∀ i, i ≠ j → d i = .leaf))
    rintro (hall | ⟨hk,j,hj,hleaf⟩)
    · left
      intro i
      obtain ⟨a,rfl⟩ := e.surjective i
      exact (sub a).leaf_iff.mp (hall a)
    · refine Or.inr ⟨hk, e j, ih j hj, ?_⟩
      intro i hi
      obtain ⟨a,rfl⟩ := e.surjective i
      exact (sub a).leaf_iff.mp (hleaf a (fun h => hi (congrArg e h)))

theorem isBroom_iff {t u : Tree} (h : Isomorphic t u) : t.IsBroom ↔ u.IsBroom :=
  ⟨h.broom_map, h.symm.broom_map⟩

/-- Invariance of both sums in the paper formula, without any division hypotheses on the weight. -/
theorem paper_parts_eq {t u : Tree} (h : Isomorphic t u) (w : ℝ) :
    t.paperNumerator w = u.paperNumerator w ∧ t.paperDenominator w = u.paperDenominator w := by
  induction h with
  | leaf => exact ⟨rfl,rfl⟩
  | @node k c d e sub ih =>
    let sc := fun i => (c i).leaves
    let sd := fun i => (d i).leaves
    have hsize : ∀ i, sc i = sd (e i) := fun i => (sub i).leaves_eq
    have hweight : paperWeight sc w = paperWeight sd w := by
      unfold paperWeight
      rw [Fintype.sum_equiv e sc sd hsize]
    have hp (i) : paperProb sc w i = paperProb sd w (e i) := by
      unfold paperProb
      rw [hsize i, hweight]
    have hent : paperEntropy sc w = paperEntropy sd w := by
      apply Fintype.sum_equiv e
      intro i
      rw [hp i]
    constructor
    · change paperWeight sc w * paperEntropy sc w + ∑ i, (c i).paperNumerator w =
        paperWeight sd w * paperEntropy sd w + ∑ i, (d i).paperNumerator w
      rw [hweight, hent, Fintype.sum_equiv e _ (fun j => (d j).paperNumerator w) (fun i => (ih i).1)]
    · change paperWeight sc w + ∑ i, (c i).paperDenominator w =
        paperWeight sd w + ∑ i, (d i).paperDenominator w
      rw [hweight, Fintype.sum_equiv e _ (fun j => (d j).paperDenominator w) (fun i => (ih i).2)]

theorem paperJ_eq {t u : Tree} (h : Isomorphic t u) (w : ℝ) : t.paperJ w = u.paperJ w := by
  rcases h.paper_parts_eq w with ⟨ha,hb⟩
  simp only [paperJ, ha, hb]

end Isomorphic

def isomorphismSetoid : Setoid Tree where
  r := Isomorphic
  iseqv := ⟨Isomorphic.refl, Isomorphic.symm, Isomorphic.trans⟩

end Tree

/-- An unlabeled, nonplane rooted tree, with internal vertices of arity at least two. -/
def UnorderedTree := Quotient Tree.isomorphismSetoid

namespace UnorderedTree

def ofTree (t : Tree) : UnorderedTree := Quotient.mk Tree.isomorphismSetoid t

theorem ofTree_eq_iff {t u : Tree} : ofTree t = ofTree u ↔ Tree.Isomorphic t u :=
  Quotient.eq

def leaves : UnorderedTree → ℕ :=
  Quotient.lift Tree.leaves (fun _ _ h => Tree.Isomorphic.leaves_eq h)

def IsBroom : UnorderedTree → Prop :=
  Quotient.lift Tree.IsBroom (fun _ _ h => propext (Tree.Isomorphic.isBroom_iff h))

def paperJ (t : UnorderedTree) (w : ℝ) : ℝ :=
  Quotient.lift (fun t : Tree => t.paperJ w) (fun _ _ h => Tree.Isomorphic.paperJ_eq h w) t

@[simp] theorem leaves_ofTree (t : Tree) : (ofTree t).leaves = t.leaves := rfl
@[simp] theorem isBroom_ofTree (t : Tree) : (ofTree t).IsBroom ↔ t.IsBroom := Iff.rfl
@[simp] theorem paperJ_ofTree (t : Tree) (w : ℝ) : (ofTree t).paperJ w = t.paperJ w := rfl

end UnorderedTree

/-- Every minimizer of the paper's weighted index on unordered tree shapes is a broom. -/
theorem unordered_conjecture_five_paper (w : ℝ) (hw : 0 < w) (t : UnorderedTree)
    (ht : 2 ≤ t.leaves)
    (hmin : ∀ u : UnorderedTree, u.leaves = t.leaves → t.paperJ w ≤ u.paperJ w) :
    t.IsBroom := by
  induction t using Quotient.inductionOn with
  | _ t => exact conjecture_five_paper w hw t ht (fun u h => hmin (.ofTree u) h)

/-- Every leaf count in the conjecture's domain has an unordered broom attaining the minimum. -/
theorem unordered_conjecture_five_paper_exists (n : ℕ) (hn : 2 ≤ n) (w : ℝ) (hw : 0 < w) :
    ∃ t : UnorderedTree, t.leaves = n ∧ t.IsBroom ∧
      ∀ u : UnorderedTree, u.leaves = n → t.paperJ w ≤ u.paperJ w := by
  obtain ⟨t, ht, hb, hm⟩ := conjecture_five_paper_exists n hn w hw
  refine ⟨.ofTree t,ht,hb,?_⟩
  intro u
  induction u using Quotient.inductionOn with
  | _ u => exact hm u

end
end Broom
