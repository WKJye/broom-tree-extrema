import MarkedTrees
noncomputable section
open Finset Real
namespace WeightedBroom.Marked
open Structure

/-- Erasing the mark embeds the distinguished first child in the ordinary tree model. -/
def Tree.erase : Tree → Broom.Tree
  | .leaf => .leaf
  | .node q t c => .node q (Fin.cases t.erase c)
@[simp] theorem erase_size (t : Tree) : t.erase.leaves=t.leaves := by
  induction t with
  | leaf => rfl
  | node q t c ih => simp [Tree.erase,Tree.leaves,Fin.sum_univ_succ,ih]
theorem erase_pieces (t : Tree) : t.A 1=t.erase.A ∧ t.B 1=t.erase.B := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | node q t c ih =>
    constructor
    · simp [Tree.erase,Tree.A,block,M,Fin.sum_univ_succ, Broom.rootCost, Broom.h, h,ih.1]
      ring_nf
    · simp [Tree.erase,Tree.B,M,Fin.sum_univ_succ,ih.2]; ring

/-- Every ordinary tree has a marked representative, by proceeding through the
first child; reconstruction erases exactly to the input. -/
def selectFirst : Broom.Tree → Tree :=
  Broom.Tree.rec .leaf (fun q c ts => .node q (ts 0) (fun i => c i.succ))
theorem erase_select (t : Broom.Tree) : (selectFirst t).erase=t := by
  induction t with
  | leaf => rfl
  | node q c ih =>
    change Broom.Tree.node q (Fin.cases (selectFirst (c 0)).erase (fun i => c i.succ))=_
    rw [ih 0]
    congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem equal_weight_global (t : Tree) (ht : 2≤t.leaves)
    (best : ∀ u : Tree, u.leaves=t.leaves → t.J 1≤u.J 1) : t.erase.IsBroom := by
  apply Broom.conjecture_five _ (by simpa using ht)
  intro u hu
  have he : (selectFirst u).leaves=t.leaves := by rw [←erase_size,erase_select,hu,erase_size]
  have hh := best (selectFirst u) he
  simpa only [Tree.J,(erase_pieces t).1,(erase_pieces t).2,(erase_pieces (selectFirst u)).1,
    (erase_pieces (selectFirst u)).2,erase_select,Broom.Tree.J] using hh

def canonical : ℕ → ℕ → Tree
  | 0,k => bush k
  | t+1,k => peel (canonical t k)
@[simp] theorem canonical_size (t k : ℕ) : (canonical t k).leaves=t+k+2 := by
  induction t with
  | zero => simp [canonical]
  | succ t ih => simp [canonical,ih]; omega
theorem canonical_deep (t k : ℕ) : (canonical t k).deepBroom := by
  induction t with
  | zero => exact ⟨fun _ => rfl, Or.inl rfl⟩
  | succ t ih => exact ⟨fun _ => rfl, Or.inr ⟨rfl,ih⟩⟩
theorem deep_is_canonical (t : Tree) (hn : 2≤t.leaves) (hd : t.deepBroom) :
    ∃ b k, t=canonical b k := by
  induction t with
  | leaf => contradiction
  | node q t c ih =>
    obtain ⟨hc,hh⟩ := hd
    have he : c=fun _ => Broom.Tree.leaf := funext hc
    subst c
    by_cases hl : t=.leaf
    · subst t; exact ⟨0,q,rfl⟩
    · have hb : 2≤t.leaves := by
        have := leaves_pos t; have := (leaves_leaf_iff t).not.mpr hl; omega
      obtain ⟨rfl,h⟩ := hh.resolve_left hl
      obtain ⟨b,k,rfl⟩ := ih hb h
      exact ⟨b+1,k,rfl⟩

/-- The constructive linear minimizers have at most n-2 handle steps. -/
theorem exists_best_of_rule {w : ℝ} (hw : 1<w) (rules : ∀ r : ℝ, 0<r → r≤1 → NodeRule w r)
    (n : ℕ) (hn : 2≤n) : ∃ t : Tree, t.leaves=n ∧ t.deepBroom ∧
      ∀ u : Tree, u.leaves=n → t.J w ≤ u.J w := by
  classical
  let z := fun j : ℕ => canonical j (n-2-j)
  let s := Finset.range (n-1)
  have hm : 0 ∈ s := by simp [s]; omega
  obtain ⟨i,hi,hiMin⟩ := exists_min_image s (fun j => (z j).J w) ⟨0,hm⟩
  have il : i<n-1 := mem_range.mp hi
  have hs : (z i).leaves=n := by simp [z]; omega
  have toStar := (hiMin 0 hm).trans (bush_small w hw.le (n-2))
  have rpos : 0<(z i).J w := div_pos (A_pos hw.le _ (hs ▸ hn)) (B_pos hw.le _ (hs ▸ hn))
  let r := (z i).J w
  obtain ⟨a,ha,hb,hv⟩ := attain w r (show 1≤n by omega)
  obtain ⟨b,k,he⟩ := deep_is_canonical a (ha.symm ▸ hn) hb
  have nb := (congrArg Tree.leaves he).symm.trans ha
  rw [canonical_size] at nb
  have hbm : b ∈ s := mem_range.mpr (by omega)
  have hk : n-2-b=k := by omega
  have he' : z b=a := by dsimp [z]; rw [hk,←he]
  have hbest : r≤a.J w := he' ▸ hiMin b hbm
  have hlin := (le_div_iff₀ (B_pos hw.le a (ha.symm ▸ hn))).mp hbest
  have vn : 0≤V w r n := by linarith
  refine ⟨z i,hs,canonical_deep _ _,?_⟩
  intro u hu
  apply (le_div_iff₀ (B_pos hw.le _ (hu.symm ▸ hn))).2
  have hh := (linear_structure toStar (rules r rpos toStar) u).1
  change V w r u.leaves ≤ u.A w - r*u.B w at hh
  rw [hu] at hh; change r*u.B w ≤ u.A w; linarith

end WeightedBroom.Marked
