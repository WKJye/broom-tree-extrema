import FirstTie
noncomputable section
open Real Set Filter
open scoped Topology Classical
namespace HeavyMono.First

lemma first_excludes_binary : ∀ᶠ n : ℕ in atTop, ¬Best n 1 (firstWeight n) := by
  let s := fun n : ℕ => if Best n 1 (firstWeight n) then 1 else optimal n (firstWeight n)
  have val : ∀ᶠ n : ℕ in atTop,1≤firstWeight n ∧ Best n (s n) (firstWeight n) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    refine ⟨first_ge_one n,?_⟩;dsimp [s];split_ifs with h
    · exact h
    · exact optimal_spec hn _
  have large := (optimal_scale first_sublinear val).2.2.eventually_gt_atTop 1
  filter_upwards [large] with n h
  intro b;dsimp [s] at h;rw [if_pos b,Nat.cast_one] at h;exact lt_irrefl _ h

theorem first_winners : ∀ᶠ n : ℕ in atTop,∀ j, Best n j (firstWeight n) ↔
    j=init n ∨ j=other n := by
  filter_upwards [other_valid,first_excludes_binary,adjacent_first,eventually_ge_atTop (1:ℕ)] with n v b adj hn
  intro j;constructor
  · intro h
    have l := optimal_head_antitone (optimal_spec hn 1).1 (optimal_spec hn 1).2.1 h.1 h.2.1 le_rfl v.1 (optimal_spec hn 1).2.2 h.2.2
    change j ≤ init n at l
    have j1 := h.1
    have jne : j≠1 := by rintro rfl;exact b h
    have up := HeavyJump.winners_adjacent v.1.le h v.2.1 (by omega) l
    have eq := adj.1
    omega
  · rintro (rfl|rfl)
    · exact v.2.1
    · exact v.2.2.1

/-- Immediately to the right of the first threshold only the adjacent shorter head wins. -/
theorem first_right_unique : ∀ᶠ n : ℕ in atTop,other n+1=init n ∧ ∃ ε>0,
    ∀ w∈Ioo (firstWeight n) (firstWeight n+ε),∀ j, Best n j w ↔ j=other n := by
  filter_upwards [other_valid,adjacent_first,first_winners] with n v adj win
  let x := firstWeight n
  let a := init n
  let b := other n
  let candidates := ((Finset.Icc 1 n).erase a).erase b
  have B : Best n b x := v.2.2.1
  have A : Best n a x := v.2.1
  have near : ∀ᶠ w in 𝓝 x,∀ j∈candidates,score n b w<score n j w := by
    apply (eventually_all_finset _).mpr;intro j hj
    obtain ⟨jne,hm⟩ := Finset.mem_erase.mp hj
    obtain ⟨jne',mem⟩ := Finset.mem_erase.mp hm
    obtain ⟨j1,jn⟩ := Finset.mem_Icc.mp mem
    apply (score_cont (w:=x) B.1 B.2.1 v.1.le).tendsto.eventually_lt (score_cont (w:=x) j1 jn v.1.le).tendsto
    apply lt_of_le_of_ne (B.2.2 _ j1 jn)
    intro e
    exact (win j).mp ⟨j1,jn,fun i hi hm=>e ▸ B.2.2 i hi hm⟩ |>.elim jne' jne
  obtain ⟨ε,ep,cond⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨adj.1,ε,ep,?_⟩
  intro w hw
  have defeat (j : ℕ) (lo : 1≤j) (hi : j≤n) (ne : j≠b) : score n b w<score n j w := by
    by_cases ja : j=a
    · subst j; apply pair_crossing (by exact_mod_cast B.1) (by exact_mod_cast adj.1.le) (by exact_mod_cast A.2.1) v.1.le hw.1
      exact B.2.2 _ A.1 A.2.1
    exact cond (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hw.1.le)];linarith [hw.2])
      j (Finset.mem_erase.mpr ⟨ne,Finset.mem_erase.mpr ⟨ja,Finset.mem_Icc.mpr ⟨lo,hi⟩⟩⟩)
  intro j;constructor
  · intro h;by_contra ne;exact not_le_of_gt (defeat j h.1 h.2.1 ne) (h.2.2 _ B.1 B.2.1)
  · rintro rfl;refine ⟨B.1,B.2.1,?_⟩;intro i hi hm
    rcases eq_or_ne i b with rfl|ne
    · exact le_rfl
    · exact (defeat i hi hm ne).le
end HeavyMono.First
