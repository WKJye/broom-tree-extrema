import JumpFinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

namespace HeavyJump
open Set Filter Topology
noncomputable section
set_option autoImplicit false

private lemma T_cont {s : ℕ} (hs : 2 ≤ s) : ContinuousOn (T (s:ℝ)) (Ici 1) := by
  have hsr : (2:ℝ) ≤ s := by exact_mod_cast hs
  intro w hw
  have hw' : 1≤w := hw
  apply ContinuousAt.continuousWithinAt
  unfold T F H
  have nz : ((s:ℝ)-1)*(w+(s:ℝ)/2) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  fun_prop (disch := first | assumption | positivity | linarith)

private lemma C_cont {m : ℕ} (hm : 1≤m) : ContinuousOn (C ((m:ℝ)+1)) (Ici 1) := by
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  intro w hw
  have hw' : 1≤w := hw
  apply ContinuousAt.continuousWithinAt
  unfold C H
  have nz : ((m:ℝ)+1-1)*(w+((m:ℝ)+1)/2) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  fun_prop (disch := first | assumption | positivity | linarith)

private def cand (m : ℕ) := Finset.Icc 2 m
private lemma cand_ne {m : ℕ} (hm : 2≤m) : (cand m).Nonempty :=
  ⟨2, Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩
private def gapMax (m : ℕ) (hm : 2≤m) (w : ℝ) :=
  (cand m).sup' (cand_ne hm) (fun s => T s w) - C ((m:ℝ)+1) w

private lemma gap_cont {m : ℕ} (hm : 2≤m) : ContinuousOn (gapMax m hm) (Ici 1) := by
  apply ContinuousOn.sub _ (C_cont (by omega))
  exact ContinuousOn.finset_sup'_apply (cand_ne hm) (fun s hs => T_cont (Finset.mem_Icc.mp hs).1)

private lemma terminal_exists_above {m : ℕ} (hm : 2≤m) {u : ℝ} (hu : 1≤u)
    (up : ∃ s : ℕ, 2≤s ∧ s≤m ∧ C ((m:ℝ)+1) u < T s u) :
    ∃ w, u<w ∧ wins m 1 w ∧ ∃ j : ℕ, 2≤j ∧ wins m j w := by
  classical
  obtain ⟨s,hs,hsm,hc⟩ := up
  have ref : 0<gapMax m hm u := by
    apply sub_pos.mpr
    exact hc.trans_le (Finset.le_sup' (fun j => T (j:ℝ) u) (s:=cand m) (Finset.mem_Icc.mpr ⟨hs,hsm⟩))
  obtain ⟨v,hv,hvery⟩ := ((eventually_gt_atTop u).and (eventually_binary m)).exists
  have hve : gapMax m hm v < 0 := by
    obtain ⟨j,hj,eq⟩ := Finset.exists_mem_eq_sup' (cand_ne hm) (fun j => T (j:ℝ) v)
    have jh := Finset.mem_Icc.mp hj
    unfold gapMax; rw [eq]
    exact sub_neg.mpr ((competition (hu.trans hv.le) jh.1 jh.2).1.mp (hvery j jh.1 jh.2))
  have cont := (gap_cont hm).mono (show Icc u v ⊆ Ici 1 from fun x hx => hu.trans hx.1)
  obtain ⟨w,hw,hzero⟩ := intermediate_value_Icc' hv.le cont (show (0:ℝ) ∈ Icc _ _ from ⟨hve.le,ref.le⟩)
  have uw : u < w := lt_of_le_of_ne hw.1 (fun e => by subst w; linarith)
  have hw1 := hu.trans uw.le
  obtain ⟨j,hj,eq⟩ := Finset.exists_mem_eq_sup' (cand_ne hm) (fun j => T (j:ℝ) w)
  have jh := Finset.mem_Icc.mp hj
  have maxeq : (cand m).sup' (cand_ne hm) (fun j => T (j:ℝ) w) = C ((m:ℝ)+1) w := sub_eq_zero.mp hzero
  have allle (i : ℕ) (hi : 2≤ i) (him : i≤m) : T i w ≤ C ((m:ℝ)+1) w := by
    rw [← maxeq]
    exact Finset.le_sup' (s:=cand m) (fun j => T (j:ℝ) w) (Finset.mem_Icc.mpr ⟨hi,him⟩)
  have bestc : wins m 1 w := by
    refine ⟨by decide,by omega,?_⟩
    intro i hi him
    by_cases he : i=1
    · simp [he]
    · exact (competition hw1 (by omega) him).2.mpr (allle i (by omega) him)
  have cEqual : broomScore m 1 w = broomScore m j w := by
    have ec := eq.symm.trans maxeq
    apply le_antisymm (bestc.2.2 j (by omega) jh.2)
    apply le_of_not_gt
    intro l
    exact ((competition hw1 jh.1 jh.2).1.mp l).ne ec
  exact ⟨w,uw,bestc,j,jh.1,jh.1.trans' (by decide),jh.2,
    fun i hi him => cEqual ▸ bestc.2.2 i hi him⟩

theorem terminal_jump_large {m : ℕ} (hm : 25≤m+1) :
    ∃ w, 23 < w ∧ wins m 1 w ∧ ∃ j : ℕ, 3≤j ∧ wins m j w := by
  have h24 : 24≤m := by omega
  have cmref : C ((m:ℝ)+1) 23 ≤ C 25 23 := by
    rcases lt_or_eq_of_le h24 with h|h
    · have a := caterpillar_score_decreases (w:=23) (by norm_num) (a:=24) (b:=m) (by norm_num) h
      norm_num at a
      exact a.le
    · subst m; norm_num
  obtain ⟨_,_,adv,advC⟩ := cutoff_four_signs
  obtain ⟨w,hw,hc,j,hj,hbest⟩ := terminal_exists_above (m:=m) (by omega) (u:=23)
    (by norm_num) ⟨3,by decide,by omega,cmref.trans_lt advC⟩
  refine ⟨w,hw,hc,j,?_,hbest⟩
  by_contra hn
  obtain rfl : j=2 := by omega
  have t := challenger_persistence (by norm_num : (2:ℝ)≤2) (by norm_num : (2:ℝ)<3)
    (by norm_num : (1:ℝ)≤23) hw adv.le
  have hw1 : 1≤w := by linarith
  have c3 := (competition hw1 (s:=3) (by decide) (by omega : 3≤m)).2.mp
    (hc.2.2 3 (by decide) (by omega))
  have b2 := (competition hw1 (s:=2) (by decide) (by omega : 2≤m)).1.mpr (t.trans_le c3)
  exact (not_lt_of_ge (hbest.2.2 1 (by decide) (by omega))) b2

/-- A global co-optimum in broom parameter space which skips at least one head.
The minimum possible ordinary-head count is 1; total head size adds the heavy leaf. -/
def hasJump (m : ℕ) := ∃ w : ℝ, 1≤w ∧ ∃ p j : ℕ,
  p+2≤j ∧ wins m p w ∧ wins m j w

theorem jump_iff_twenty_five (m : ℕ) : hasJump m ↔ 25≤m+1 := by
  constructor
  · rintro ⟨w,hw,p,j,sep,hp,hj⟩
    by_contra hn
    by_cases h1 : 2≤p
    · have e := winners_adjacent hw hp hj h1 (by omega)
      omega
    · have p1 := hp.1
      obtain rfl : p=1 := by omega
      have e := no_small_jump hw (by omega) (by omega) hp hj
      omega
  · intro hn
    obtain ⟨w,hw,hbin,j,hj,hbest⟩ := terminal_jump_large hn
    exact ⟨w,by linarith,1,j,by omega,hbin,hbest⟩

private lemma ordered_winners {m i j : ℕ} {w v : ℝ} (hw : 1≤w) (hv : w<v)
    (hi : wins m i w) (hj : wins m j v) : j≤ i :=
  HeavyMono.optimal_head_antitone hi.1 hi.2.1 hj.1 hj.2.1 hw hv hi.2.2 hj.2.2

/-- For every n≥25 the head of size three is absent even as a co-optimum. -/
theorem never_three_leaf {m : ℕ} (hn : 25≤m+1) {v : ℝ} (hv : 1≤v) : ¬wins m 2 v := by
  obtain ⟨w,hw,hc,j,hj,hjbest⟩ := terminal_jump_large hn
  intro hb
  rcases lt_trichotomy v w with h|h|h
  · have e := ordered_winners hv h hb hjbest
    omega
  · subst v
    have e := challenger_persistence (by norm_num : (2:ℝ)≤2) (by norm_num : (2:ℝ)<3)
      (by norm_num : (1:ℝ)≤23) hw cutoff_four_signs.2.2.1.le
    have hw' : 1≤w := by linarith
    have three := (competition hw' (s:=3) (by decide) (by omega : 3≤m)).2.mp
      (hc.2.2 3 (by decide) (by omega))
    have strict := (competition hw' (s:=2) (by decide) (by omega : 2≤m)).1.mpr (e.trans_le three)
    exact (not_lt_of_ge (hb.2.2 1 (by decide) (by omega))) strict
  · have e := ordered_winners (by linarith) h hc hb
    omega

/-- There is at most one weight at which the binary caterpillar shares the minimum.
At any larger weight all permissible longer heads lose strictly. -/
theorem unique_terminal_weight {m p q : ℕ} {u v : ℝ} (hu : 1≤u) (hv : 1≤v)
    (hp : 2≤p) (hq : 2≤q) (h1u : wins m 1 u) (hpu : wins m p u)
    (h1v : wins m 1 v) (hqv : wins m q v) : u=v := by
  rcases lt_trichotomy u v with h|h|h
  · have e := ordered_winners hu h h1u hqv
    omega
  · exact h
  · have e := ordered_winners hv h h1v hpu
    omega

private lemma equal_weight_bounds : C 5 1 < T 2 1 ∧ T 2 1 < C 4 1 := by
  have lt5 := Real.log_lt_log (show 0 < (5:ℝ)^5 by norm_num) (show (5:ℝ)^5 < (3/2:ℝ)^21 by norm_num)
  have lt4 := Real.log_lt_log (show 0 < (3/2:ℝ)^27 by norm_num) (show (3/2:ℝ)^27 < (4:ℝ)^8 by norm_num)
  rw [Real.log_pow,Real.log_pow,Real.log_div (by norm_num) (by norm_num)] at lt5 lt4
  norm_num1 at lt5 lt4
  have lp : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have T2 : T 2 1 = (3/2)*(Real.log 3-Real.log 2) := by
    unfold T F H
    norm_num
    field_simp
    ring
  rw [T2]
  unfold C H
  norm_num1
  simp only [Real.log_one,mul_zero,sub_zero]
  constructor <;> linarith only [lt5,lt4]

/-- Exactly the small leaf counts with an actual nontrivial final adjacent switch. -/
theorem terminal_three_small {m : ℕ} (hm : 5≤m+1) (hu : m+1≤24) :
    ∃ w, 1 < w ∧ wins m 1 w ∧ wins m 2 w := by
  have h4 : 4≤m := by omega
  have cmp : C ((m:ℝ)+1) 1 ≤ C 5 1 := by
    rcases lt_or_eq_of_le h4 with h|h
    · have e := caterpillar_score_decreases (w:=1) (by norm_num) (a:=4) (b:=m) (by norm_num) h
      norm_num at e; exact e.le
    · subst m; norm_num
  obtain ⟨w,hw,hc,j,hj,hbest⟩ := terminal_exists_above (m:=m) (by omega) (u:=1)
    le_rfl ⟨2,by decide,by omega,cmp.trans_lt equal_weight_bounds.1⟩
  obtain rfl := no_small_jump hw.le hu hj hc hbest
  exact ⟨w,hw,hc,hbest⟩

theorem no_switch_at_most_four {m : ℕ} (hm : 1≤m) (hsmall : m+1≤4) {w : ℝ} (hw : 1≤w)
    {s : ℕ} (hs : 2≤s) (hsm : s≤m) : broomScore m 1 w < broomScore m s w := by
  have cmp : C 4 1 ≤ C ((m:ℝ)+1) 1 := by
    rcases lt_or_eq_of_le (show m≤3 by omega) with h|h
    · have e := caterpillar_score_decreases (w:=1) (by norm_num) (a:=m) (b:=3) hm h
      norm_num at e; exact e.le
    · subst m; norm_num
  have t2 := equal_weight_bounds.2.trans_le cmp
  have t3 : T 3 1 < T 2 1 := by
    by_contra! h
    have d := challenger_persistence (t:=2) (s:=3) (by norm_num) (by norm_num) (w:=1) (by norm_num)
      (v:=45/2) (by norm_num) h
    exact (not_lt_of_ge cutoff_four_signs.1.le) d
  have d0 : broomScore m 1 1 < broomScore m s 1 := by
    apply (competition le_rfl hs hsm).1.mpr
    rcases eq_or_lt_of_le hs with e|e
    · subst s; exact t2
    · exact (challenger_dominance le_rfl t3 (by omega : 3≤s)).trans t2
  rcases eq_or_lt_of_le hw with e|e
  · subst w; exact d0
  · have d := HeavyMono.pair_crossing (m:=(m:ℝ)) (t:=1) (s:=(s:ℝ)) (by norm_num)
      (by exact_mod_cast hs) (by exact_mod_cast hsm) (w:=1) le_rfl e (by simpa [broomScore] using d0.le)
    simpa [broomScore] using d

end
end HeavyJump
