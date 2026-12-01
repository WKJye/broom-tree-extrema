import JumpFirstRoot

open Set Filter
open scoped Topology
noncomputable section
namespace HeavyJump

/-- Strict winner on all available heads, with the usual head-index range. -/
def uniqueHead (m s : ℕ) (w : ℝ) :=
  1 ≤ s ∧ s ≤ m ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → j ≠ s → broomScore m s w < broomScore m j w

/-- Actual open intervals witnessing the two phase winners; neither endpoint tie nor
optimality at the transition point itself is built into this definition. -/
def twoSided (m left right : ℕ) (w : ℝ) : Prop :=
  ∃ a b : ℝ, 1 ≤ a ∧ a < w ∧ w < b ∧
    (∀ v ∈ Ioo a w, uniqueHead m left v) ∧ (∀ v ∈ Ioo w b, uniqueHead m right v)

private lemma cross {m i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hm : j ≤ m)
    {u v : ℝ} (hu : 1 ≤ u) (huv : u < v) (h : broomScore m i u ≤ broomScore m j u) :
    broomScore m i v < broomScore m j v :=
  HeavyMono.pair_crossing (by exact_mod_cast hi) (by exact_mod_cast (show i+1 ≤ j by omega))
    (by exact_mod_cast hm) hu huv h

private lemma losers_near {m s : ℕ} {w : ℝ} (hw : 1 < w) (hs : wins m s w) :
    ∀ᶠ v in 𝓝 w, ∀ k ∈ Finset.Icc 1 m, ¬wins m k w → broomScore m s v < broomScore m k v := by
  apply (eventually_all_finset _).mpr
  intro k hk
  obtain ⟨low,high⟩ := Finset.mem_Icc.mp hk
  by_cases eq : wins m k w
  · exact Eventually.of_forall (fun _ h => False.elim (h eq))
  have lt : broomScore m s w < broomScore m k w := by
    apply lt_of_le_of_ne (hs.2.2 k low high)
    intro same;apply eq
    exact ⟨low,high,fun j l h => same ▸ hs.2.2 j l h⟩
  have cs := (score_continuous hs.1 hs.2.1 w hw.le).continuousAt (Ici_mem_nhds hw)
  have ck := (score_continuous low high w hw.le).continuousAt (Ici_mem_nhds hw)
  exact (cs.tendsto.eventually_lt ck.tendsto lt).mono (fun _ h _ => h)

/-- At an interior weight, the largest tied head wins alone just to the left,
and the smallest one wins alone just to the right. Every other tied head can
only occur at the transition point inside this neighborhood. -/
theorem extremal_heads_are_sides {m lo hi : ℕ} {w : ℝ} (hw : 1 < w)
    (hlo : wins m lo w) (hhi : wins m hi w)
    (ends : ∀ j, wins m j w → lo ≤ j ∧ j ≤ hi) : twoSided m hi lo w := by
  have stable := (losers_near hw hhi).and (losers_near hw hlo)
  obtain ⟨a,b,hab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp stable
  refine ⟨max 1 a,b,le_max_left _ _,max_lt hw hab.1,hab.2,?_,?_⟩
  · intro v hv
    have w1 : 1 ≤ v := (le_max_left _ _).trans hv.1.le
    have neighbor := sub (show v∈Ioo a b from ⟨(le_max_right _ _).trans_lt hv.1,hv.2.trans hab.2⟩)
    refine ⟨hhi.1,hhi.2.1,?_⟩
    intro k hk hkm ne
    by_cases win : wins m k w
    · have klt : k < hi := lt_of_le_of_ne (ends k win).2 ne
      by_contra! h
      exact (not_lt_of_ge (hhi.2.2 k hk hkm)) (cross hk klt hhi.2.1 w1 hv.2 h)
    · exact neighbor.1 k (Finset.mem_Icc.mpr ⟨hk,hkm⟩) win
  · intro v hv
    have neighbor := sub (show v∈Ioo a b from ⟨hab.1.trans hv.1,hv.2⟩)
    refine ⟨hlo.1,hlo.2.1,?_⟩
    intro k hk hkm ne
    by_cases win : wins m k w
    · exact cross hlo.1 (lt_of_le_of_ne (ends k win).1 ne.symm) hkm hw.le hv.1 (hlo.2.2 k hk hkm)
    · exact neighbor.2 k (Finset.mem_Icc.mpr ⟨hk,hkm⟩) win

private lemma extrema {m i : ℕ} {w : ℝ} (hi : wins m i w) :
    ∃ lo hi, wins m lo w ∧ wins m hi w ∧ ∀ k, wins m k w → lo ≤ k ∧ k ≤ hi := by
  classical
  let K := (Finset.Icc 1 m).filter (fun s => wins m s w)
  have valid {j} : j∈K ↔ wins m j w := by
    constructor
    · intro h;exact (Finset.mem_filter.mp h).2
    · intro h;exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1,h.2.1⟩,h⟩
  have non : K.Nonempty := ⟨i,valid.mpr hi⟩
  exact ⟨K.min' non,K.max' non,valid.mp (K.min'_mem non),valid.mp (K.max'_mem non),
    fun k hk => ⟨K.min'_le _ (valid.mpr hk),K.le_max' _ (valid.mpr hk)⟩⟩

private lemma eq_unique {m i j : ℕ} {v : ℝ} (a : uniqueHead m i v) (b : uniqueHead m j v) : i=j := by
  by_contra h
  exact lt_asymm (a.2.2 j b.1 b.2.1 (Ne.symm h)) (b.2.2 i a.1 a.2.1 h)

private lemma sides_unique {m i j k l : ℕ} {w : ℝ} (h : twoSided m i j w)
    (g : twoSided m k l w) : i=k ∧ j=l := by
  obtain ⟨a,b,_,aw,wb,A,B⟩ := h
  obtain ⟨c,d,_,cw,wd,C,D⟩ := g
  obtain ⟨u,hu,uw⟩ := exists_between (max_lt aw cw)
  obtain ⟨v,wv,hv⟩ := exists_between (lt_min wb wd)
  exact ⟨eq_unique (A _ ⟨(le_max_left _ _).trans_lt hu,uw⟩) (C _ ⟨(le_max_right _ _).trans_lt hu,uw⟩),
    eq_unique (B _ ⟨wv,hv.trans_le (min_le_left _ _)⟩) (D _ ⟨wv,hv.trans_le (min_le_right _ _)⟩)⟩

/-- Conversely, the endpoint co-optima of any actual switch are extreme in the indicated
order. In particular its left and right winners are still globally optimal at the endpoint. -/
theorem sides_are_extremal {m i j : ℕ} {w : ℝ} (h : twoSided m i j w) :
    1 < w ∧ wins m i w ∧ wins m j w ∧ ∀ k, wins m k w → j ≤ k ∧ k ≤ i := by
  obtain ⟨a,b,ha,aw,wb,A,B⟩ := h
  have wp := ha.trans_lt aw
  obtain ⟨v,hv,vw⟩ := exists_between aw
  have ii := A v ⟨hv,vw⟩
  obtain ⟨s,hh⟩ := HeavyMono.First.exists_best (n:=m) (show 0 < m by have := ii.1;have := ii.2.1;omega) w
  obtain ⟨lo,hi,l,r,p⟩ := extrema (show wins m s w from hh)
  obtain ⟨rfl,rfl⟩ := sides_unique (i:=i) (j:=j) ⟨a,b,ha,aw,wb,A,B⟩ (extremal_heads_are_sides wp l r p)
  exact ⟨wp,r,l,p⟩

theorem actual_jump_iff_cooptimal_jump (m : ℕ) :
    (∃ w : ℝ, ∃ i j : ℕ, j+2 ≤ i ∧ twoSided m i j w) ↔ hasJump m := by
  constructor
  · rintro ⟨w,i,j,sep,g⟩
    obtain ⟨hw,hi,hj,_⟩ := sides_are_extremal g
    exact ⟨w,hw.le,j,i,sep,hj,hi⟩
  · rintro ⟨w,hw,p,j,sep,P,J⟩
    have gt : 1 < w := lt_of_le_of_ne hw (by rintro rfl; have := initial_winner_unique P J; omega)
    obtain ⟨lo,hi,L,H,bounds⟩ := extrema P
    have bp := bounds p P
    have bj := bounds j J
    exact ⟨w,hi,lo,by omega,extremal_heads_are_sides gt L H bounds⟩

/-- The actual one-sided phase winners skip at least one head precisely from 25 leaves on. -/
theorem actual_jump_iff_twenty_five (m : ℕ) :
    (∃ w : ℝ, ∃ i j : ℕ, j+2 ≤ i ∧ twoSided m i j w) ↔ 25 ≤ m+1 :=
  (actual_jump_iff_cooptimal_jump m).trans (jump_iff_twenty_five m)

theorem actual_jump_at_last {m i j : ℕ} {w : ℝ} (sep : j+2 ≤ i) (h : twoSided m i j w) :
    j=1 ∧ w=last m := by
  have h25 := (actual_jump_iff_twenty_five m).mp ⟨w,i,j,sep,h⟩
  obtain ⟨hw,hi,hj,p⟩ := sides_are_extremal h
  have eq : j=1 := by
    by_contra ne
    have hj1 := hj.1
    have adj := winners_adjacent hw.le hj hi (by omega) (by omega)
    omega
  subst j
  obtain ⟨ha,hb,k,hk,hc⟩ := last_spec (show 4 ≤ m by omega)
  exact ⟨rfl,unique_terminal_weight hw.le ha (by omega) hk hj hi hb hc⟩

/-- Each n from the cutoff onward has exactly one open-interval jump weight. -/
theorem unique_actual_jump {m : ℕ} (hm : 25 ≤ m+1) :
    ∃! w : ℝ, ∃ i j : ℕ, j+2 ≤ i ∧ twoSided m i j w := by
  obtain ⟨w,i,j,g,h⟩ := (actual_jump_iff_twenty_five m).mpr hm
  refine ⟨w,⟨i,j,g,h⟩,?_⟩
  rintro v ⟨k,l,g',h'⟩
  exact (actual_jump_at_last g' h').2.trans (actual_jump_at_last g h).2.symm

/-- Every nontrivial last threshold admits a single left-neighborhood winner
and a right neighborhood on which the binary head is strictly best. -/
theorem last_phase_sides {m : ℕ} (hm : 4 ≤ m) :
    ∃ s : ℕ, 2 ≤ s ∧ twoSided m s 1 (last m) ∧
      ∀ k, wins m k (last m) → k ≤ s := by
  obtain ⟨hw,c,j,hj,jbest⟩ := last_spec hm
  have gt := (last_greatest_root hm).1.1
  obtain ⟨lo,hi,l,r,p⟩ := extrema c
  have h0 := (p 1 c).1
  obtain rfl : lo=1 := by have := l.1; omega
  exact ⟨hi,hj.trans (p j jbest).2,extremal_heads_are_sides gt l r p,fun k h => (p k h).2⟩

theorem phase_departure_nondecreasing {m M i j : ℕ} (hm : 4 ≤ m) (lt : m < M)
    (h : twoSided m i 1 (last m)) (g : twoSided M j 1 (last M)) : i ≤ j := by
  obtain ⟨_,_,a,h2,A⟩ := last_spec hm
  obtain ⟨_,_,b,h3,B⟩ := last_spec (show 4 ≤ M by omega)
  have I := sides_are_extremal h
  have J := sides_are_extremal g
  exact last_head_nondecreasing hm lt (h2.trans (I.2.2.2 a A).2) (h3.trans (J.2.2.2 b B).2) I.2.1 J.2.1

end HeavyJump
