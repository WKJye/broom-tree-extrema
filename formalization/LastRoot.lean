import PhaseBridge

open Set Real Filter
namespace HeavyJump
noncomputable section

def rootSet (m : ℕ) := {w : ℝ | 1<w ∧ ∃ s : ℕ, 2≤s ∧ s≤m ∧ broomScore m 1 w=broomScore m s w}

theorem last_greatest_root {m : ℕ} (hm : 4≤m) : IsGreatest (rootSet m) (last m) := by
  obtain ⟨hw,hb,s,hs,hh⟩ := last_spec hm
  have gt : 1<last m := lt_of_le_of_ne hw (by
    intro e; rw [←e] at hb hh
    have := initial_winner_unique hb hh; omega)
  refine ⟨⟨gt,s,hs,hh.2.1,le_antisymm (hb.2.2 s (by omega) hh.2.1) (hh.2.2 1 le_rfl hb.2.1)⟩,?_⟩
  rintro w ⟨_,s,hs,hsm,eq⟩
  by_contra! h
  exact (after_terminal hb hw h hs hsm).ne eq

theorem score_continuous {m s : ℕ} (hs : 1≤s) (hm : s≤m) : ContinuousOn (broomScore m s) (Ici 1) := by
  have a : 1≤(s:ℝ) := by exact_mod_cast hs
  have b : (s:ℝ)≤m := by exact_mod_cast hm
  intro w hw
  have v : 1≤w := hw
  apply ContinuousAt.continuousWithinAt
  unfold broomScore HeavyMono.score
  apply ContinuousAt.div ((HeavyMono.numer_deriv (by linarith : 0<w) (by linarith) (by linarith)).continuousAt)
  · unfold HeavyMono.massDen; fun_prop
  · unfold HeavyMono.massDen; exact (mul_pos (by linarith) (by linarith)).ne'

lemma crossed_once {m s : ℕ} (hs : 2≤s) (hsm : s≤m) {w v : ℝ} (hw : 1≤w) (hv : w<v)
    (e : broomScore m 1 w≤broomScore m s w) : broomScore m 1 v<broomScore m s v :=
  HeavyMono.pair_crossing (by norm_num) (by exact_mod_cast hs) (by exact_mod_cast hsm) hw hv e

theorem root_exists_unique {m s : ℕ} (hs : 2≤s) (hsm : s≤m)
    (h : broomScore m s 1<broomScore m 1 1) :
    ∃! w : ℝ, 1<w ∧ broomScore m 1 w=broomScore m s w := by
  obtain ⟨v,hv,hv'⟩ := ((eventually_gt_atTop (1:ℝ)).and (eventually_binary_beats hs hsm)).exists
  have cont := ((score_continuous (by omega : 1≤s) hsm).sub (score_continuous (by decide : 1≤1) (by omega : 1≤m))).mono
    (show Icc 1 v ⊆ Ici 1 from fun _ p => p.1)
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hv.le cont (show (0:ℝ) ∈ Icc _ _ from ⟨(sub_neg.mpr h).le,(sub_pos.mpr hv').le⟩)
  change broomScore m s w-broomScore m 1 w=0 at he
  have eq := (sub_eq_zero.mp he).symm
  have gt : 1<w := lt_of_le_of_ne hw.1 (by intro e; subst w; exact h.ne eq.symm)
  refine ⟨w,⟨gt,eq⟩,?_⟩
  rintro z ⟨hz,ez⟩
  rcases lt_trichotomy z w with lt|e|lt
  · exact False.elim ((crossed_once hs hsm hz.le lt ez.le).ne eq)
  · exact e
  · exact False.elim ((crossed_once hs hsm gt.le lt eq.le).ne ez)

def pairEnd (m s : ℕ) : ℝ := if h : 2≤s ∧ s≤m ∧ broomScore m s 1<broomScore m 1 1
    then Classical.choose (root_exists_unique h.1 h.2.1 h.2.2).exists else 1

theorem last_max_pair {m : ℕ} (hm : 4≤m) :
    IsGreatest ((pairEnd m) '' Icc 2 m) (last m) := by
  have hg := last_greatest_root hm
  obtain ⟨hw,s,hs,hsm,e⟩ := hg.1
  have start : broomScore m s 1<broomScore m 1 1 := lt_of_not_ge (fun h =>
    (crossed_once hs hsm le_rfl hw h).ne e)
  have pre : 2≤s ∧ s≤m ∧ broomScore m s 1<broomScore m 1 1 := ⟨hs,hsm,start⟩
  refine ⟨⟨s,⟨hs,hsm⟩,?_⟩,?_⟩
  · rw [pairEnd,dif_pos pre]
    exact (root_exists_unique hs hsm start).unique (Classical.choose_spec (root_exists_unique hs hsm start).exists) ⟨hw,e⟩
  · rintro _ ⟨j,⟨hj,hjm⟩,rfl⟩
    rw [pairEnd]; split_ifs with p
    · obtain ⟨gt,e⟩ := Classical.choose_spec (root_exists_unique p.1 p.2.1 p.2.2).exists
      exact hg.2 ⟨gt,j,hj,hjm,e⟩
    · exact hw.le
end
end HeavyJump
