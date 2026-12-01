import PhaseScore
import JumpLast
open HeavyJump Real Set
namespace BroomPhase

def allBeat (m s p q : ℕ) : Bool := (List.range m).all fun j => (j+1==s) || beats m s (j+1) p q
def skipBeat (m s p q : ℕ) : Bool := (List.range (s-2)).all fun j => beats m 1 (j+2) p q
def Strict (m s : ℕ) (w : ℝ) := 1≤s ∧ s≤m ∧ ∀ j : ℕ,1≤j → j≤m → j≠s → broomScore m s w<broomScore m j w
lemma Strict.win {m s : ℕ} {w : ℝ} (h : Strict m s w) : wins m s w := by
  refine ⟨h.1,h.2.1,?_⟩;intro j l u;by_cases e : j=s
  · rw [e]
  · exact (h.2.2 j l u e).le
lemma Strict.only {m s j : ℕ} {w : ℝ} (h : Strict m s w) (g : wins m j w) : j=s := by
  by_contra ne;exact not_le_of_gt (h.2.2 j g.1 g.2.1 ne) (g.2.2 _ h.1 h.2.1)
lemma allBeat_ok {m s p q : ℕ} (hs : 1≤s) (hm : s≤m) (hq : 0<q) (hp : q≤p)
    (h : allBeat m s p q=true) : Strict m s ((p:ℝ)/q) := by
  refine ⟨hs,hm,?_⟩;intro j lo hi ne
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have a := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  apply beats_sound hs hm lo hi hq hp
  simpa [show j+1≠s from ne] using a
lemma skipBeat_ok {m s p q : ℕ} (hm : s≤m) (hq : 0<q) (hp : q≤p)
    (h : skipBeat m s p q=true) (j : ℕ) (lo : 2≤j) (hi : j<s) :
    broomScore m 1 ((p:ℝ)/q)<broomScore m j ((p:ℝ)/q) := by
  have a := List.all_eq_true.mp h (j-2) (List.mem_range.mpr (by omega))
  change beats m 1 (j-2+2) p q=true at a
  rw [show j-2+2=j by omega] at a
  exact beats_sound (by omega) (by omega) (by omega) (by omega) hq hp a

theorem terminal_bounds {m s : ℕ} {l u : ℝ} (hm : 4≤m) (hs : 2≤s)
    (hl : 1≤l) (hu : 1≤u) (L : Strict m s l) (U : Strict m 1 u)
    (skipped : ∀ j : ℕ,2≤j → j<s → broomScore m 1 l<broomScore m j l) :
    l<last m ∧ last m<u ∧ (∀ j, wins m j (last m) ↔ j=1 ∨ j=s) := by
  obtain ⟨hw,bin,j,j2,jw⟩ := last_spec hm
  have left : l<last m := by
    by_contra! bad;rcases bad.eq_or_lt with e|h
    · rw [e] at bin;have eq := L.only bin;omega
    · have eq := HeavyMono.optimal_head_antitone bin.1 bin.2.1 L.1 L.2.1 hw h bin.2.2 L.win.2.2;omega
  have right : last m<u := by
    by_contra! bad;rcases bad.eq_or_lt with e|h
    · rw [←e] at jw;have eq := U.only jw;omega
    · have eq := HeavyMono.optimal_head_antitone U.1 U.2.1 jw.1 jw.2.1 hu h U.win.2.2 jw.2.2;omega
  have sel (k : ℕ) (k2 : 2≤k) (kw : wins m k (last m)) : k=s := by
    have bound := HeavyMono.optimal_head_antitone L.1 L.2.1 kw.1 kw.2.1 hl left L.win.2.2 kw.2.2
    apply le_antisymm bound;by_contra! lt
    have defeat := HeavyMono.pair_crossing (m:=(m:ℝ)) (s:=(k:ℝ)) (t:=1) (by norm_num)
      (by exact_mod_cast k2) (by exact_mod_cast kw.2.1) hl left (by simpa [broomScore] using (skipped k k2 lt).le)
    exact not_le_of_gt (show broomScore m 1 (last m)<broomScore m k (last m) by simpa [broomScore] using defeat) (kw.2.2 1 (by omega) (by omega))
  refine ⟨left,right,fun k=>⟨fun kw=>?_,?_⟩⟩
  · by_cases e : k=1
    · exact Or.inl e
    · exact Or.inr (sel k (by have := kw.1;omega) kw)
  · rintro (rfl|rfl)
    · exact bin
    · simpa [sel j j2 jw] using jw
end BroomPhase
