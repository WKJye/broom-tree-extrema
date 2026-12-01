import JumpClassification

namespace HeavyJump
noncomputable section
set_option autoImplicit false

/-- The binary head and at least one longer head share the optimal score. -/
def terminal (m : ℕ) (w : ℝ) := 1≤w ∧ wins m 1 w ∧ ∃ s : ℕ, 2≤s ∧ wins m s w

private theorem terminal_ex {m : ℕ} (hm : 4≤m) : ∃ w, terminal m w := by
  by_cases h : 25≤m+1
  · obtain ⟨w,hw,hc,j,hj,hb⟩ := terminal_jump_large h
    exact ⟨w,by linarith,hc,j,by omega,hb⟩
  · obtain ⟨w,hw,hc,hb⟩ := terminal_three_small (by omega) (by omega : m+1≤24)
    exact ⟨w,hw.le,hc,2,by decide,hb⟩

/-- Last transition as a function of the number of ordinary leaves. -/
def last (m : ℕ) := if h : 4≤m then Classical.choose (terminal_ex h) else (1:ℝ)

theorem last_spec {m : ℕ} (hm : 4≤m) : terminal m (last m) := by
  rw [last,dif_pos hm]
  exact Classical.choose_spec (terminal_ex hm)

theorem after_terminal {m s : ℕ} {w v : ℝ} (hc : wins m 1 w) (hw : 1≤w) (h : w<v)
    (hs : 2≤s) (hsm : s≤m) : broomScore m 1 v < broomScore m s v := by
  have e := HeavyMono.pair_crossing (m:=(m:ℝ)) (t:=1) (s:=(s:ℝ)) (by norm_num)
    (by exact_mod_cast hs) (by exact_mod_cast hsm) hw h
    (by simpa [broomScore] using hc.2.2 s (by omega) hsm)
  simpa [broomScore] using e

theorem terminal_eq_challenger {m s : ℕ} {w : ℝ} (hw : 1≤w) (hc : wins m 1 w)
    (hs : 2≤s) (hb : wins m s w) : T s w = C ((m:ℝ)+1) w := by
  have v := competition hw hs hb.2.1
  apply le_antisymm (v.2.mp (hc.2.2 s (by omega) hb.2.1))
  apply le_of_not_gt
  intro e
  exact (not_lt_of_ge (hb.2.2 1 (by decide) hc.2.1)) (v.1.mpr e)

theorem last_strict {m M : ℕ} (hm : 4≤m) (hM : m<M) : last m < last M := by
  obtain ⟨hw,hc,s,hs,hb⟩ := last_spec hm
  obtain ⟨hv,hcv,_⟩ := last_spec (show 4≤M by omega)
  have low := caterpillar_score_decreases hw (a:=m) (by omega) hM
  have heq := terminal_eq_challenger hw hc hs hb
  have hsM : s≤M := hb.2.1.trans hM.le
  have loses : ¬broomScore M 1 (last m) ≤ broomScore M s (last m) := by
    rw [(competition hw hs hsM).2,heq]; exact not_le_of_gt low
  rcases lt_trichotomy (last m) (last M) with h|h|h
  · exact h
  · rw [h] at loses
    exact False.elim (loses (hcv.2.2 s (by omega) hsM))
  · exact False.elim (loses (after_terminal hcv hv h hs hsM).le)

theorem last_head_nondecreasing {m M s t : ℕ} (hm : 4≤m) (hM : m<M)
    (hs : 2≤s) (ht : 2≤t) (hb : wins m s (last m)) (hb' : wins M t (last M)) :
    s≤t := by
  by_contra hn
  have hts : t<s := by omega
  obtain ⟨hw,hc,_⟩ := last_spec hm
  obtain ⟨hv,hcv,_⟩ := last_spec (show 4≤M by omega)
  have htm := hts.le.trans hb.2.1
  have hsM := hb.2.1.trans hM.le
  have a := (competition hw ht htm).2.mp (hc.2.2 t (by omega) htm)
  rw [← terminal_eq_challenger hw hc hs hb] at a
  have b := challenger_persistence (by exact_mod_cast ht : (2:ℝ)≤t)
    (by exact_mod_cast hts : (t:ℝ)<s) hw (last_strict hm hM) a
  rw [terminal_eq_challenger hv hcv ht hb'] at b
  have d := (competition hv hs hsM).2.mp (hcv.2.2 s (by omega) hsM)
  exact (not_lt_of_ge d) b

end
end HeavyJump
