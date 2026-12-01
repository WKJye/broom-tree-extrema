import ExtensionExtremaExchange
import ExtensionMatching

/-! E01. Equal-mass block contractions for trees with arbitrary positive
real leaf weights, zero internal weights, and at least two children per branch. -/
noncomputable section
namespace ExtensionExtrema.LeafMerge
open Real WeightedBroom ExtensionExtrema.Exchange ExtensionExtrema.Exchange.Tree
-- The strict Shannon bound already proved for the matching reduction takes
-- arbitrary positive real child masses; only its tree-level corollary needs occupancy.
open private Research.Matching.entropy_max from ExtensionMatching

def Balanced : Tree → Prop
  | .leaf _ => True
  | .branch _ a b f => a.mass=b.mass ∧ (∀ i, (f i).mass=a.mass) ∧
      Balanced a ∧ Balanced b ∧ ∀ i, Balanced (f i)

private theorem local_score (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    let T := Tree.branch k a b f
    let N := (h T.mass-h a.mass-h b.mass-∑ i,h (f i).mass)/log (k+2:ℝ)
    N ≤ T.mass ∧ (N=T.mass ↔ a.mass=b.mass ∧ ∀ i, (f i).mass=a.mass) := by
  let c : Fin (k+2) → Tree := Fin.cons a (Fin.cons b f)
  have H := Research.Matching.entropy_max (n:=k+2) (by omega) (fun i => (c i).mass) (fun i => (c i).mass_pos)
  have hm : (∑ i, (c i).mass) = (Tree.branch k a b f).mass := by
    simp [c,Fin.sum_univ_succ,Tree.mass,add_assoc]
  have hh : (∑ i, h (c i).mass) = h a.mass+h b.mass+∑ i, h (f i).mass := by
    simp [c,Fin.sum_univ_succ,add_assoc]
  have eql : (∀ i j, (c i).mass = (c j).mass) ↔ a.mass=b.mass ∧ ∀ i, (f i).mass=a.mass := by
    constructor
    · intro he
      exact ⟨he 0 (Fin.succ 0),fun i => he i.succ.succ 0⟩
    · rintro ⟨hab,hf⟩
      have ha (i) : (c i).mass=a.mass := by
        refine Fin.cases rfl (fun j => ?_) i
        exact Fin.cases hab.symm hf j
      exact fun i j => (ha i).trans (ha j).symm
  simpa only [show CloneTree.h = WeightedBroom.h from rfl,hm,hh,sub_add_eq_sub_sub,eql,Nat.cast_add,Nat.cast_ofNat] using H

theorem deficit (t : Tree) : t.num ≤ t.den ∧ (t.num=t.den ↔ Balanced t) := by
  induction t with
  | leaf w => simp [Tree.num,Tree.den,Balanced]
  | branch k a b f ha hb hf =>
    have H := local_score k a b f
    dsimp only at H
    have tails := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hf i).1)
    simp only [Tree.den,Tree.num,Balanced]
    constructor
    · linarith [H.1,ha.1,hb.1]
    · constructor
      · intro eq
        have l := H.2.mp (by linarith [H.1,ha.1,hb.1])
        have s : (∑ i, (f i).num) = ∑ i, (f i).den := by linarith [H.1,ha.1,hb.1]
        have all := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) => (hf i).1).mp s
        exact ⟨l.1,l.2,ha.2.mp (by linarith [H.1,hb.1]),hb.2.mp (by linarith [H.1,ha.1]),
          fun i => (hf i).2.mp (all i (Finset.mem_univ i))⟩
      · rintro ⟨hab,hf',aa,bb,ff⟩
        rw [H.2.mpr ⟨hab,hf'⟩,ha.2.mpr aa,hb.2.mpr bb,
          Finset.sum_congr rfl (fun i _ => (hf i).2.mpr (ff i))]

/-- The singleton convention is score zero. Every internal root has a
positive denominator, so full score there directly tests equal child masses. -/
theorem full_score_iff (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    (Tree.branch k a b f).score=1 ↔ Balanced (.branch k a b f) := by
  rw [Tree.score,div_eq_one_iff_eq (branch_den_pos k a b f).ne']
  exact (deficit _).2

/-- Initial forest of singleton leaves, retaining repetitions. -/
def tips : Tree → Multiset Tree
  | .leaf w => {.leaf w}
  | .branch _ a b f => tips a+tips b+∑ i, tips (f i)

/-- A finite sequence of contractions. One step consumes any two or more
equal-mass blocks, puts their new parent back and leaves the other blocks available. -/
inductive Merges : Multiset Tree → Multiset Tree → Prop
  | done (s : Multiset Tree) : Merges s s
  | step {k : ℕ} {a b : Tree} {f : Fin k → Tree} {rest out : Multiset Tree}
      (hab : a.mass=b.mass) (hf : ∀ i, (f i).mass=a.mass)
      (next : Merges ({Tree.branch k a b f}+rest) out) :
      Merges (({a}+{b}+∑ i, ({f i} : Multiset Tree))+rest) out

private theorem Merges.trans {s t u : Multiset Tree} (a : Merges s t) (b : Merges t u) : Merges s u := by
  induction a with
  | done => exact b
  | step hab hf _ ih => exact .step hab hf (ih b)

private theorem Merges.frame {s t : Multiset Tree} (a : Merges s t) (r : Multiset Tree) :
    Merges (s+r) (t+r) := by
  induction a with
  | done => exact .done _
  | step hab hf _ ih =>
    simp only [add_assoc] at ih ⊢
    simpa only [add_assoc] using (Merges.step hab hf ih)

private theorem parallel {s t v w : Multiset Tree} (a : Merges s t) (b : Merges v w) :
    Merges (s+v) (t+w) := by
  apply (a.frame v).trans
  simpa only [add_comm] using b.frame t

private theorem parallel_sum {k : ℕ} (s t : Fin k → Multiset Tree) (hs : ∀ i, Merges (s i) (t i)) :
    Merges (∑ i, s i) (∑ i, t i) := by
  have h (L : Finset (Fin k)) : Merges (∑ i ∈ L, s i) (∑ i ∈ L, t i) := by
    induction L using Finset.induction_on with
    | empty => simpa using Merges.done 0
    | insert a S hm ih => simpa [Finset.sum_insert,hm] using parallel (hs a) ih
  exact h Finset.univ

theorem assemble {t : Tree} (h : Balanced t) : Merges (tips t) {t} := by
  induction t with
  | leaf w => exact .done _
  | branch k a b f ha hb hf =>
    obtain ⟨ab,ff,aa,bb,fs⟩ := h
    have p := parallel (parallel (ha aa) (hb bb))
      (parallel_sum _ _ (fun i => hf i (fs i)))
    apply p.trans
    simpa only [add_zero] using
      (Merges.step (rest:=0) ab ff (Merges.done ({Tree.branch k a b f}+0)))

private def allBalanced (s : Multiset Tree) := ∀ t∈s, Balanced t

private theorem Merges.preserves {s t : Multiset Tree} (p : Merges s t)
    (h : allBalanced s) : allBalanced t := by
  induction p with
  | done => exact h
  | @step k a b f r o hab hf _ ih =>
    apply ih
    intro u hu
    rcases Multiset.mem_add.mp hu with hu | hu
    · rw [Multiset.mem_singleton.mp hu]
      refine ⟨hab,hf,h a (by simp),h b (by simp),?_⟩
      intro i
      apply h
      simp only [Multiset.mem_add,Finset.mem_sum,Multiset.mem_singleton]
      exact Or.inl (Or.inr ⟨i,Finset.mem_univ i,rfl⟩)
    · exact h u (Multiset.mem_add.mpr (Or.inr hu))

private theorem balanced_tips (t : Tree) : allBalanced (tips t) := by
  induction t with
  | leaf w => simp [allBalanced,tips,Balanced]
  | branch k a b f ha hb hf =>
    intro s hs
    simp only [tips,Multiset.mem_add,Finset.mem_sum] at hs
    rcases hs with (h|h)|⟨i,_,h⟩
    · exact ha s h
    · exact hb s h
    · exact hf i s h

/-- Every scoring tree, including ties and repeated masses, is recovered as a
specific witness for successive equal-block merges. -/
theorem score_one_iff_merges (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    let t := Tree.branch k a b f
    t.score = 1 ↔ Merges (tips t) {t} := by
  dsimp only
  rw [full_score_iff]
  exact ⟨assemble,fun p => p.preserves (balanced_tips _) _ (by simp)⟩

private theorem tips_finset (f : Fin k → Tree) :
    (∑ i, ({f i} : Multiset Tree)).bind tips = ∑ i, tips (f i) := by
  have h (s : Finset (Fin k)) :
      (∑ i ∈ s, ({f i} : Multiset Tree)).bind tips = ∑ i ∈ s, tips (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha,ih]
  exact h Finset.univ

private theorem Merges.tips_eq {s t : Multiset Tree} (p : Merges s t) :
    s.bind tips = t.bind tips := by
  induction p with
  | done => rfl
  | step _ _ _ ih => simpa [tips,tips_finset,add_assoc] using ih

/-- An externally supplied leaf multiset can be merged into this particular
tree exactly when it is its true leaf inventory and the tree reaches score one. -/
theorem input_merges_iff (w : Multiset Weight) (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    let t := Tree.branch k a b f
    Merges (w.map Tree.leaf) {t} ↔ tips t = w.map Tree.leaf ∧ t.score=1 := by
  dsimp only
  constructor
  · intro p
    have hw : (w.map Tree.leaf).bind tips = w.map Tree.leaf := by
      clear p
      induction w using Multiset.induction_on with
      | empty => simp
      | cons a w ih => simp [tips,ih]
    have he := p.tips_eq
    rw [hw,Multiset.singleton_bind] at he
    exact ⟨he.symm,(score_one_iff_merges k a b f).mpr (he ▸ p)⟩
  · rintro ⟨he,hw⟩
    simpa only [he] using (score_one_iff_merges k a b f).mp hw

/-- The arities encountered on a path from the root to a leaf of weight x. -/
inductive ArityPath : Tree → ℝ → List ℕ → Prop
  | tip (w : Weight) : ArityPath (.leaf w) w.val []
  | left {a b : Tree} {f : Fin k → Tree} (p : ArityPath a x q) :
      ArityPath (.branch k a b f) x ((k+2)::q)
  | right {a b : Tree} {f : Fin k → Tree} (p : ArityPath b x q) :
      ArityPath (.branch k a b f) x ((k+2)::q)
  | rest {a b : Tree} {f : Fin k → Tree} (i : Fin k) (p : ArityPath (f i) x q) :
      ArityPath (.branch k a b f) x ((k+2)::q)

private theorem exists_path (t : Tree) {x : ℝ} (hx : x∈t.leaves) : ∃ q, ArityPath t x q := by
  induction t with
  | leaf w =>
    obtain rfl := Multiset.mem_singleton.mp hx
    exact ⟨[],.tip w⟩
  | branch k a b f ha hb hf =>
    simp only [Tree.leaves,Multiset.mem_add,Finset.mem_sum] at hx
    rcases hx with (h|h)|⟨i,_,h⟩
    · obtain ⟨q,p⟩ := ha h; exact ⟨_,.left p⟩
    · obtain ⟨q,p⟩ := hb h; exact ⟨_,.right p⟩
    · obtain ⟨q,p⟩ := hf i h; exact ⟨_,.rest i p⟩

private theorem parent_mass {k : ℕ} {a b : Tree} {f : Fin k → Tree}
    (hu : Balanced (.branch k a b f)) :
    (Tree.branch k a b f).mass=(k+2)*a.mass := by
  obtain ⟨ab,hm,_,_,_⟩ := hu
  simp [Tree.mass,←ab,hm]; ring

/-- The root/leaf ratio is the product of the actual arities on its path.
No integrality assumption on individual leaf weights is required. -/
theorem path_mass {t : Tree} {x : ℝ} {q : List ℕ} (p : ArityPath t x q) (ht : Balanced t) :
    t.mass=(q.prod : ℝ)*x := by
  induction p with
  | tip => simp [Tree.mass]
  | left p ih =>
    rw [parent_mass ht,ih ht.2.2.1]
    simp [mul_assoc]
  | right p ih =>
    rw [parent_mass ht,ht.1,ih ht.2.2.2.1]
    simp [mul_assoc]
  | rest i p ih =>
    rw [parent_mass ht,←ht.2.1 i,ih (ht.2.2.2.2 i)]
    simp [mul_assoc]

private theorem path_pos {t : Tree} {x : ℝ} {q : List ℕ} (p : ArityPath t x q) : 0 < x := by
  induction p with
  | tip w => exact w.property
  | left _ h | right _ h | rest _ _ h => exact h

/-- An input yielding a perfect tree must have positive integral total-to-leaf
ratios. Each ratio comes with a path witnessing its factorization. -/
theorem integral_ratios {t : Tree} (ht : Balanced t) {x : ℝ} (hx : x∈t.leaves) :
    ∃ q : List ℕ, ArityPath t x q ∧ 0<q.prod ∧ t.mass/x=(q.prod:ℝ) := by
  obtain ⟨q,p⟩ := exists_path t hx
  have hp := path_mass p ht
  have xpos := path_pos p
  have hpNat : 0 < q.prod := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.cast_zero,zero_mul] at hp
    exact t.mass_pos.ne' hp
  exact ⟨q,p,hpNat,(div_eq_iff xpos.ne').mpr hp⟩

end ExtensionExtrema.LeafMerge
