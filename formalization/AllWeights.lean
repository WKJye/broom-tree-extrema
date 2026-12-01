import PhaseBridge
noncomputable section
namespace WeightedBroom.Marked
open Research.EqualUnique HeavyJump

private lemma mark_one (t : Tree) : t.J 1=t.erase.J := by
  rw [Tree.J,Broom.Tree.J,(erase_pieces t).1,(erase_pieces t).2]

/-- The feasible head-size set of the global tree problem, including W=1.
Canonical representation: m+1 leaves, s+1 leaves in the terminal head. -/
theorem head_global_all_weights {m s : ℕ} (hs : 1≤s) (hm : s≤m) {w : ℝ} (hw : 1≤w) :
    wins m s w ↔ ∀ u : Tree, u.leaves=m+1 → (canonical (m-s) (s-1)).J w≤u.J w := by
  have size : (canonical (m-s) (s-1)).leaves=m+1 := by rw [canonical_size];omega
  rcases eq_or_lt_of_le hw with rfl|gt
  · have head := initial_win_iff hs hm
    have formJ (b k : ℕ) : (canonical b k).J 1=Broom.HeadSize.paperBroomIndex (b+k+2) (k+2) :=
      (mark_one _).trans (score_eq_paper b k)
    constructor
    · intro win u hu
      obtain ⟨z,hz,_,min⟩ := Broom.conjecture_five_paper_exists (m+1) (by omega) 1 zero_lt_one
      obtain ⟨b,k,iso,sz,opt⟩ := optimum_head zero_lt_one z hz (by omega) min
      have smaller := (head.mp win).2.2 (k+2) (by omega) (by omega)
      have low:= min u.erase ((erase_size u).trans hu)
      rw [iso.paperJ_eq 1,Broom.Tree.paperJ_eq _ zero_lt_one,Broom.Tree.paperJ_eq _ zero_lt_one,
         score_eq_paper,sz] at low
      rw [formJ,show m-s+(s-1)+2=m+1 by omega,show s-1+2=s+1 by omega,mark_one u]
      exact smaller.trans low
    · intro good
      apply head.mpr
      refine ⟨by omega,by omega,?_⟩
      intro k hk hkm
      have h:=good (canonical ((m+1)-k) (k-2)) (by rw [canonical_size];omega)
      rw [formJ,formJ,show m-s+(s-1)+2=m+1 by omega,show s-1+2=s+1 by omega,
        show m+1-k+(k-2)+2=m+1 by omega,show k-2+2=k by omega] at h
      exact h
  · rw [head_wins_iff hs hm gt]
    constructor
    · rintro ⟨b,k,hk,hb,h⟩
      rw [canonical_size] at hb
      have ek : k=s-1 := by omega
      have eb : b=m-s := by omega
      simpa only [ek,eb] using h
    · intro h;exact ⟨_,_,by omega,size,h⟩
end WeightedBroom.Marked
