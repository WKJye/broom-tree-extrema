import Handle

noncomputable section
open Real Set Filter
open scoped Topology Classical
namespace HeavyMono.First

lemma exists_best {n : ℕ} (hn : 0<n) (w : ℝ) : ∃ s, Best n s w := by
  let S := Finset.Icc 1 n
  have h : S.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨s,hs,hsmin⟩ := S.exists_min_image (fun j : ℕ => score n j w) h
  have hmem := Finset.mem_Icc.mp hs
  exact ⟨s,hmem.1,hmem.2,fun j h1 h2 => hsmin j (Finset.mem_Icc.mpr ⟨h1,h2⟩)⟩

def optimal (n : ℕ) (w : ℝ) := if hn : 0<n then Classical.choose (exists_best hn w) else 0
lemma optimal_spec {n : ℕ} (hn : 0<n) (w : ℝ) : Best n (optimal n w) w := by
  rw [optimal,dif_pos hn]; exact Classical.choose_spec (exists_best hn w)

def lost (n : ℕ) : Set ℝ := {w | 1≤w ∧ ∃ j : ℕ,1≤j ∧ j≤n ∧ score n j w<score n (optimal n 1) w}
/-- The first weight at which the initial optimum is displaced, expressed by the infimum of
weights at which it is strictly beaten. Use value 1 when no displacement occurs. -/
def firstWeight (n : ℕ) := if (lost n).Nonempty then sInf (lost n) else 1
lemma first_ge_one (n : ℕ) : 1≤firstWeight n := by
  unfold firstWeight; split_ifs with h
  · exact le_csInf h (fun _ hu => hu.1)
  · rfl
lemma first_le {n : ℕ} {w : ℝ} (hw : w∈lost n) : firstWeight n≤w := by
  rw [firstWeight,if_pos ⟨w,hw⟩]
  exact csInf_le ⟨1,fun _ hu => hu.1⟩ hw

lemma eventual_loss {v : ℝ} (hv : 0<v) : ∀ᶠ n : ℕ in atTop, v*n∈lost n := by
  classical
  let w := fun n : ℕ => v*(n:ℝ)
  let init := fun n : ℕ => optimal n 1
  let check := fun n : ℕ => if Best n (init n) (w n) then init n else optimal n (w n)
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have wtop : Tendsto w atTop atTop := top.const_mul_atTop hv
  have valid0 : ∀ᶠ n : ℕ in atTop, 1≤(fun _ : ℕ => (1:ℝ)) n ∧ Best n (init n) 1 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn using ⟨le_rfl,optimal_spec hn _⟩
  have valid : ∀ᶠ n : ℕ in atTop, 1≤w n ∧ Best n (check n) (w n) := by
    filter_upwards [eventually_ge_atTop (1:ℕ), wtop.eventually_ge_atTop 1] with n hn h1
    refine ⟨h1,?_⟩; dsimp [check]; split_ifs with hh
    · exact hh
    · exact optimal_spec hn _
  have weight : Tendsto (fun n : ℕ => w n/n) atTop (𝓝 v) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [top.eventually_gt_atTop 0] with n hn; dsimp [w]; field_simp
  have hi := handle_asymptotic (s:=init) (w:=fun _ => 1) le_rfl
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop top) valid0
  have hc := handle_asymptotic (s:=check) hv.le weight valid
  have gap : sqrt (2*(1+(0:ℝ))*log 2) < sqrt (2*(1+v)*log 2) := by
    apply sqrt_lt_sqrt (by positivity)
    nlinarith only [mul_pos hv (log_pos (by norm_num : (1:ℝ)<2))]
  obtain ⟨cut,hh1,hh2⟩ := exists_between gap
  filter_upwards [hi.eventually (gt_mem_nhds hh1),hc.eventually (lt_mem_nhds hh2),valid,eventually_ge_atTop (1:ℕ)] with n lt1 lt2 val hn
  have ltg := lt1.trans lt2
  have dif : check n≠init n := by
    intro eq; rw [eq] at ltg; exact lt_irrefl _ ltg
  have lostBest : ¬Best n (init n) (w n) := by
    intro hh; exact dif (if_pos hh)
  have hinit : Best n (init n) 1 := optimal_spec hn _
  obtain ⟨j,hj,hm,hlose⟩ : ∃ j : ℕ, 1≤j ∧ j≤n ∧ score n j (w n)<score n (init n) (w n) := by
    apply Classical.byContradiction; intro hh; push_neg at hh
    apply lostBest
    exact ⟨hinit.1,hinit.2.1,hh⟩
  exact ⟨val.1,j,hj,hm,hlose⟩

/-- At arbitrary total leaf count n+1, the first displacement weight is o(n). -/
theorem first_sublinear : Tendsto (fun n : ℕ => firstWeight n/(n:ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha; filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact ha.trans_le (div_nonneg (zero_le_one.trans (first_ge_one n)) (by positivity))
  intro b hb
  have pos : 0<b/2 := by linarith
  filter_upwards [eventual_loss pos,eventually_ge_atTop (1:ℕ)] with n hl hn
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have le := first_le hl
  exact (div_lt_iff₀ n0).mpr (le.trans_lt (mul_lt_mul_of_pos_right (by linarith) n0))
end HeavyMono.First
