import GlobalTree
import HeadSize

open Real
noncomputable section
namespace Research.EqualUnique
open WeightedBroom.Marked
abbrev form (b k : ℕ) := (canonical b k).erase

private theorem children_erase_peel {t : Tree} (i : Fin 2) (hi : i≠0) :
    (Fin.cases (motive:=fun _ : Fin 2 => Broom.Tree) t.erase (fun _ : Fin 1 => Broom.Tree.leaf) i)=Broom.Tree.leaf := by
  refine Fin.cases ?_ (fun j => ?_) i hi
  · simp
  · intro _
    rfl

theorem all_brooms_have_form (t : Broom.Tree) (ht : t.IsBroom) (hn : 2≤t.leaves) :
    ∃ b k, Broom.Tree.Isomorphic t (form b k) := by
  induction t with
  | leaf => contradiction
  | node q c ih =>
    rcases ht with h|⟨rfl,j,hj,hs⟩
    · refine ⟨0,q,.node (Equiv.refl _) (fun i => ?_)⟩
      rw [h i]
      change Broom.Tree.Isomorphic .leaf (Fin.cases Broom.Tree.leaf (fun _ => Broom.Tree.leaf) i)
      refine Fin.cases ?_ (fun _ => ?_) i <;> exact .leaf
    · by_cases h : (c j).leaves=1
      · have hall (i) : c i=.leaf := by
          by_cases hh : i=j
          · subst i; exact (c j).eq_leaf_of_leaves_one h
          · exact hs i hh
        refine ⟨0,0,.node (Equiv.refl _) (fun i => ?_)⟩
        rw [hall i]
        change Broom.Tree.Isomorphic .leaf (Fin.cases Broom.Tree.leaf (fun _ => Broom.Tree.leaf) i)
        refine Fin.cases ?_ (fun _ => ?_) i <;> exact .leaf
      · have pos := (c j).one_le_leaves
        obtain ⟨b,k,hh⟩ := ih j hj (by omega)
        refine ⟨b+1,k,.node (Equiv.swap j 0) (fun i => ?_)⟩
        change Broom.Tree.Isomorphic (c i) (Fin.cases (form b k) (fun _ => Broom.Tree.leaf) ((Equiv.swap j 0) i))
        by_cases eq : i=j
        · subst i; simpa using hh
        · rw [hs i eq]
          have ne : Equiv.swap j 0 i≠0 := by
            intro p; apply eq
            exact (Equiv.swap j 0).injective (p.trans (Equiv.swap_apply_left j 0).symm)
          rw [children_erase_peel (t:=canonical b k) _ ne]
          exact .leaf

theorem score_eq_paper (b k : ℕ) : (form b k).J = Broom.HeadSize.paperBroomIndex (b+k+2) (k+2) := by
  have ht : (form b k).J = (canonical b k).J 1 := by rw [Broom.Tree.J,Tree.J,(erase_pieces _).1,(erase_pieces _).2]
  rw [ht,Broom.HeadSize.paperBroomIndex_eq,eq_div_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',mul_comm]
  rw [canonical_score (⟨1,zero_lt_one⟩:WeightedBroom.Weight) b k]
  unfold HeavyMono.score Broom.HeadSize.r
  congr 1
  · unfold HeavyMono.numer HeavyMono.f HeavyMono.a HeavyMono.h Broom.HeadSize.num Broom.HeadSize.ent
    push_cast; simp only [log_one,mul_zero,sub_zero]
    rw [show 1+((k:ℝ)+1) = k+2 by ring,show 1+((b:ℝ)+(k+1))=b+k+2 by ring]
    have hl : log ((k:ℝ)+2) ≠0 := (log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) k])).ne'
    field_simp [hl]; ring
  · unfold HeavyMono.massDen Broom.HeadSize.den; push_cast; ring

theorem optimum_head {n : ℕ} {w : ℝ} (hw : 0<w) (t : Broom.Tree) (hn : t.leaves=n) (hn2 : 2≤n)
    (best : ∀ u : Broom.Tree, u.leaves=n → t.paperJ w ≤ u.paperJ w) :
    ∃ b k, Broom.Tree.Isomorphic t (form b k) ∧ b+k+2=n ∧ Broom.HeadSize.IsPaperOptimalHead n (k+2) := by
  have broom := Broom.conjecture_five_paper w hw t (hn ▸ hn2) (fun u h => best u (h.trans hn))
  obtain ⟨b,k,hi⟩ := all_brooms_have_form t broom (hn ▸ hn2)
  have sz : b+k+2=n := by simpa only [form,erase_size,canonical_size] using hi.leaves_eq.symm.trans hn
  refine ⟨b,k,hi,sz,by omega,by omega,?_⟩
  intro j hj hjn
  have hs : (form (n-j) (j-2)).leaves=n := by simp only [form,erase_size,canonical_size]; omega
  have hh := best _ hs
  rw [hi.paperJ_eq w,Broom.Tree.paperJ_eq _ hw,Broom.Tree.paperJ_eq _ hw,score_eq_paper,score_eq_paper,sz,
    show n-j+(j-2)+2=n by omega,show j-2+2=j by omega] at hh
  exact hh

theorem unordered_unique {n : ℕ} (hn : 2≤n) {w : ℝ} (hw : 0<w) :
    ∃! t : Broom.UnorderedTree, t.leaves=n ∧ ∀ u : Broom.UnorderedTree, u.leaves=n → t.paperJ w≤u.paperJ w := by
  obtain ⟨t,ht,_,hb⟩ := Broom.unordered_conjecture_five_paper_exists n hn w hw
  refine ⟨t,⟨ht,hb⟩,?_⟩
  intro u hu
  obtain ⟨t,rfl⟩ := Quotient.exists_rep t
  obtain ⟨u,rfl⟩ := Quotient.exists_rep u
  obtain ⟨bt,kt,it,st,ot⟩ := optimum_head hw t ht hn (fun v hv => hb (.ofTree v) hv)
  obtain ⟨bu,ku,iu,su,ou⟩ := optimum_head hw u hu.1 hn (fun v hv => hu.2 (.ofTree v) hv)
  have hkey := (Broom.HeadSize.paper_optimum_existsUnique hn).unique ou ot
  have eqk : ku=kt := by omega
  have eqb : bu=bt := by omega
  subst ku; subst bu
  exact Broom.UnorderedTree.ofTree_eq_iff.mpr (iu.trans it.symm)
end Research.EqualUnique
