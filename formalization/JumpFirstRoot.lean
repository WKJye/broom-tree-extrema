import LastRoot
import FirstTransition

open Set Real Filter
noncomputable section
namespace HeavyJump
open HeavyMono.First

def initialRoot (m j : ℕ) (w : ℝ) : Prop :=
  1 ≤ w ∧ 1 ≤ j ∧ j ≤ m ∧ j ≠ optimal m 1 ∧ broomScore m j w = broomScore m (optimal m 1) w

private lemma initBest {m : ℕ} (hm : 0 < m) : wins m (optimal m 1) 1 := optimal_spec hm _

private lemma initStrict {m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (hd : j ≠ optimal m 1) : broomScore m (optimal m 1) 1 < broomScore m j 1 := by
  have hi := initBest hm
  apply lt_of_le_of_ne (hi.2.2 j hj hjm)
  intro he
  apply hd
  apply initial_winner_unique _ hi
  exact ⟨hj,hjm,fun k h1 h2 => he ▸ hi.2.2 k h1 h2⟩

private lemma shorterCross {m i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    {w v : ℝ} (hw : 1 ≤ w) (hv : w < v) (h : broomScore m i w ≤ broomScore m j w) :
    broomScore m i v < broomScore m j v :=
  HeavyMono.pair_crossing (by exact_mod_cast hi) (by exact_mod_cast (show i+1 ≤ j by omega))
    (by exact_mod_cast hjm) hw hv h

private lemma root_gt {m j : ℕ} {w : ℝ} (h : initialRoot m j w) : 1 < w := by
  obtain ⟨hw,hj,hm,hd,e⟩ := h
  apply lt_of_le_of_ne hw
  rintro rfl
  exact (initStrict (by omega) hj hm hd).ne e.symm

private lemma root_shorter {m j : ℕ} {w : ℝ} (h : initialRoot m j w) : j < optimal m 1 := by
  have gt := root_gt h
  obtain ⟨_,hj,hm,hd,e⟩ := h
  by_contra! hge
  have hi := initBest (show 0<m by omega)
  exact (shorterCross hi.1 (lt_of_le_of_ne hge (Ne.symm hd)) hm le_rfl gt (hi.2.2 j hj hm)).ne e.symm

theorem initial_root_unique {m j : ℕ} {w v : ℝ} (hw : initialRoot m j w)
    (hv : initialRoot m j v) : w = v := by
  have hj := root_shorter hw
  have hi := initBest (show 0 < m by have := hw.2.1; have := hw.2.2.1; omega)
  rcases lt_trichotomy w v with lt|e|lt
  · exact False.elim ((shorterCross hw.2.1 hj hi.2.1 hw.1 lt hw.2.2.2.2.le).ne hv.2.2.2.2)
  · exact e
  · exact False.elim ((shorterCross hv.2.1 hj hi.2.1 hv.1 lt hv.2.2.2.2.le).ne hw.2.2.2.2)

private lemma root_before {m j : ℕ} {v : ℝ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hd : j ≠ optimal m 1) (hv : 1 ≤ v)
    (h : broomScore m j v ≤ broomScore m (optimal m 1) v) :
    ∃ w, initialRoot m j w ∧ w ≤ v := by
  have i := initBest (show 0<m by omega)
  have lo := initStrict (show 0<m by omega) hj hjm hd
  have ct := ((score_continuous hj hjm).sub (score_continuous i.1 i.2.1)).mono
    (show Icc 1 v ⊆ Ici 1 from fun _ g => g.1)
  obtain ⟨w,hw,e⟩ := intermediate_value_Icc' hv ct (show (0:ℝ) ∈ Icc _ _ from
    ⟨sub_nonpos.mpr h,(sub_pos.mpr lo).le⟩)
  exact ⟨w,⟨hw.1,hj,hjm,hd,sub_eq_zero.mp e⟩,hw.2⟩

private lemma some_initial_root {m : ℕ} (hm : 4 ≤ m) : ∃ j w, initialRoot m j w := by
  have hi := initBest (show 0<m by omega)
  obtain ⟨hw,hbin,j,hj,comp⟩ := last_spec hm
  have gt : 1<last m := (last_greatest_root hm).1.1
  have order := HeavyMono.optimal_head_antitone hi.1 hi.2.1 comp.1 comp.2.1 le_rfl gt hi.2.2 comp.2.2
  have diff : 1 ≠ optimal m 1 := by omega
  obtain ⟨v,hv,lose⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_binary_beats (by omega : 2≤optimal m 1) hi.2.1)).exists
  obtain ⟨w,root,_⟩ := root_before (j:=1) le_rfl (by omega) diff hv lose.le
  exact ⟨1,w,root⟩

private lemma first_root_exists {m : ℕ} (hm : 4 ≤ m) :
    ∃ q, IsLeast {w | ∃ j, initialRoot m j w} q := by
  classical
  let r (j : ℕ) : ℝ := if h : ∃ w, initialRoot m j w then Classical.choose h else 1
  have r_spec (j : ℕ) (h : ∃ w, initialRoot m j w) : initialRoot m j (r j) := by
    simpa [r,dif_pos h] using Classical.choose_spec h
  let S := (Finset.Icc 1 m).filter (fun j => ∃ w, initialRoot m j w)
  obtain ⟨j,w,root⟩ := some_initial_root hm
  have mem {t : ℕ} {x : ℝ} (p : initialRoot m t x) : t ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.2.1,p.2.2.1⟩,x,p⟩
  obtain ⟨t,ht,hmin⟩ := S.exists_min_image r ⟨j,mem root⟩
  refine ⟨r t,⟨t,r_spec _ (Finset.mem_filter.mp ht).2⟩,?_⟩
  rintro v ⟨k,p⟩
  have eq := initial_root_unique (r_spec k ⟨v,p⟩) p
  exact (hmin k (mem p)).trans_eq eq

/-- The first threshold is the smallest pairwise equality with the unique initial winner.
That initial shape is uniquely optimal below it, shares the minimum there, and is strictly
beaten at every higher weight. Indices count ordinary head leaves (physical head size minus 1). -/
theorem first_transition_exact {m : ℕ} (hm : 4 ≤ m) :
    IsLeast {w | ∃ j, initialRoot m j w} (firstWeight m) ∧
    1 < firstWeight m ∧
    (∀ w, 1≤w → w<firstWeight m → ∀ j, 1≤j → j≤m → j≠optimal m 1 →
      broomScore m (optimal m 1) w < broomScore m j w) ∧
    (wins m (optimal m 1) (firstWeight m) ∧
      ∃ j, j < optimal m 1 ∧ wins m j (firstWeight m)) ∧
    lost m = Ioi (firstWeight m) := by
  obtain ⟨q,least⟩ := first_root_exists hm
  obtain ⟨j,root⟩ := least.1
  have gt := root_gt root
  have sh := root_shorter root
  have hi := initBest (show 0<m by omega)
  have before (w : ℝ) (hw : 1≤w) (h : w<q) (k : ℕ) (hk : 1≤k) (hkm : k≤m)
      (hd : k≠optimal m 1) : broomScore m (optimal m 1) w < broomScore m k w := by
    by_contra! hnot
    obtain ⟨x,p,hx⟩ := root_before hk hkm hd hw hnot
    exact not_lt_of_ge (least.2 ⟨k,p⟩) (hx.trans_lt h)
  have best : wins m (optimal m 1) q := by
    refine ⟨hi.1,hi.2.1,?_⟩
    intro k hk hkm
    by_contra! h
    have hd : k≠optimal m 1 := by rintro rfl; exact (lt_irrefl _ h)
    obtain ⟨x,p,hx⟩ := root_before hk hkm hd gt.le h.le
    obtain rfl := le_antisymm hx (least.2 ⟨k,p⟩)
    exact h.ne p.2.2.2.2
  have cut : lost m = Ioi q := by
    ext w
    constructor
    · rintro ⟨hw,k,hk,hkm,lose⟩
      rcases lt_trichotomy w q with h|rfl|h
      · have hd : k≠optimal m 1 := by rintro rfl; exact lt_irrefl _ lose
        exact False.elim (lt_asymm lose (before w hw h k hk hkm hd))
      · exact False.elim (not_lt_of_ge (best.2.2 k hk hkm) lose)
      · exact h
    · intro h
      exact ⟨gt.le.trans (le_of_lt h),j,root.2.1,root.2.2.1,
        shorterCross root.2.1 sh hi.2.1 gt.le h root.2.2.2.2.le⟩
  have ident : firstWeight m = q := by
    rw [firstWeight,cut,if_pos (nonempty_Ioi : (Ioi q).Nonempty),csInf_Ioi]
  rw [ident]
  exact ⟨least,gt,before,⟨best,j,sh,root.2.1,root.2.2.1,fun k hk hkm =>
    root.2.2.2.2.trans_le (best.2.2 k hk hkm)⟩,cut⟩

/-- At n = 2,3,4 the convention for the empty displacement set gives firstWeight = 1. -/
theorem first_small {m : ℕ} (hm : 1 ≤ m) (hsm : m+1≤4) :
    lost m = ∅ ∧ firstWeight m = 1 := by
  have i := initBest (show 0<m by omega)
  have eq : optimal m 1 = 1 := by
    by_contra ne
    have ip := i.1
    have b := no_switch_at_most_four hm hsm le_rfl (by omega : 2≤optimal m 1) i.2.1
    exact not_lt_of_ge (i.2.2 1 le_rfl hm) b
  have empty : lost m = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    rintro w ⟨hw,k,hk,hkm,c⟩
    rw [eq] at c
    by_cases h : k=1
    · subst k; exact lt_irrefl _ c
    · exact lt_asymm c (no_switch_at_most_four hm hsm hw (by omega) hkm)
  exact ⟨empty,by simp [firstWeight,empty]⟩

end HeavyJump
