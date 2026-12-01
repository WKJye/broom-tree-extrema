import FirstSharp
noncomputable section
open Real Set Filter
open scoped Topology Classical
namespace HeavyMono.First

lemma phase_dense {r : ℕ→ℝ} {k : ℕ→ℕ} (go : Tendsto r atTop atTop)
    (step : Lim (fun n=>r (n+1)-r n) 0)
    (bracket : ∀ᶠ n : ℕ in atTop,(k n:ℝ)-1<r n ∧ r n<k n)
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    MapClusterPt x atTop (fun n => (k n:ℝ)-r n) := by
  apply mapClusterPt_iff_frequently.mpr;intro V vh
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp vh
  let d := min (ε/2) (x/2)
  have dp : 0<d := lt_min (by linarith) (by linarith [hx.1])
  obtain ⟨N,nb⟩ := eventually_atTop.mp (bracket.and (step.eventually (gt_mem_nhds dp)))
  apply frequently_atTop.mpr;intro n
  let b := max N n
  obtain ⟨q,qb⟩ := exists_nat_gt (r b+1)
  let t : ℝ := q+1-x
  have gt : r b<t := by dsimp [t];linarith [hx.2]
  have ex : ∃ i : ℕ, t≤r (b+i) := by
    obtain ⟨a,ha⟩ := eventually_atTop.mp (go.eventually_ge_atTop t)
    exact ⟨a,ha (b+a) (by omega)⟩
  let i := Nat.find ex
  have hit : t≤r (b+i) := Nat.find_spec ex
  have pos : 0 < i := by
    by_contra! e;have z : i=0 := by omega
    rw [z,Nat.add_zero] at hit;linarith
  have earlier : r (b+(i-1))<t := lt_of_not_ge (Nat.find_min ex (show i-1 < i by omega))
  have later := (nb (b+(i-1)) (by dsimp [b];omega)).2
  rw [show b+(i-1)+1=b+i by omega] at later
  have upper : r (b+i)<t+d := by linarith
  have B := (nb (b+i) (by dsimp [b];omega)).1
  have l : (q:ℝ)<r (b+i) := by dsimp [t] at hit;linarith [hx.2]
  have u : r (b+i)<(q:ℝ)+1 := by
    have := min_le_right (ε/2) (x/2)
    dsimp [t,d] at upper;linarith [hx.1]
  have eq : k (b+i)=q+1 := by
    have p : (q:ℝ)<k (b+i) := l.trans B.2
    have s : (k (b+i):ℝ)<(q:ℝ)+2 := by linarith [B.1]
    have pp : q<k (b+i) := by exact_mod_cast p
    have ss : k (b+i)<q+2 := by exact_mod_cast s
    omega
  refine ⟨b+i,by dsimp [b];omega,sub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt,eq,Nat.cast_add,Nat.cast_one]
  have de : d≤ε/2 := min_le_left _ _
  dsimp [t] at upper hit
  exact ⟨by linarith,by linarith⟩

lemma cluster_near {u v : ℕ→ℝ} (e : Lim (fun n=>v n-u n) 0) {x : ℝ}
    (h : MapClusterPt x atTop u) : MapClusterPt x atTop v := by
  apply mapClusterPt_iff_frequently.mpr;intro V vh
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp vh
  have half : 0<ε/2 := by linarith
  have near := h.frequently (Metric.ball_mem_nhds x half)
  have small := e.eventually (Metric.ball_mem_nhds 0 half)
  apply (near.and_eventually small).mono
  intro n pair;apply sub
  rcases pair with ⟨p,q⟩
  rw [Metric.mem_ball];rw [Real.dist_eq,abs_lt] at p q ⊢
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

theorem lattice_cluster {r : ℕ→ℝ} {k : ℕ→ℕ} (go : Tendsto r atTop atTop)
    (step : Lim (fun n=>r (n+1)-r n) 0)
    (bracket : ∀ᶠ n : ℕ in atTop,(k n:ℝ)-1<r n ∧ r n<k n) :
    {x | MapClusterPt x atTop (fun n => (k n:ℝ)-r n)}=Icc 0 1 := by
  apply le_antisymm
  · intro x h
    constructor
    · by_contra! neg
      have freq := h.frequently (gt_mem_nhds neg)
      obtain ⟨n,le,b⟩ := (freq.and_eventually bracket).exists
      linarith [b.2]
    · by_contra! above
      have freq := h.frequently (lt_mem_nhds above)
      obtain ⟨n,le,b⟩ := (freq.and_eventually bracket).exists
      linarith [b.1]
  · have closed : IsClosed {x | MapClusterPt x atTop (fun n => (k n:ℝ)-r n)} := isClosed_setOf_clusterPt
    rw [←closure_Ioo (by norm_num : (0:ℝ)≠1)]
    exact closure_minimal (fun _ hx=>phase_dense go step bracket hx) closed
end HeavyMono.First
