import JetLimits
import JumpThreshold
import HeadSize
noncomputable section
open Real Set Filter
open scoped Topology Classical
namespace HeavyMono.First

lemma score_one_paper {m s : ℕ} (hs : 1≤s) :
    score m s 1 = Broom.HeadSize.r (m+1:ℕ) (s+1:ℕ) := by
  have hs' : (1:ℝ)≤s := by exact_mod_cast hs
  unfold score numer massDen Broom.HeadSize.r Broom.HeadSize.num Broom.HeadSize.den Broom.HeadSize.ent
  rw [f_at_one hs']
  dsimp [h];simp only [log_one,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one]
  congr 1 <;> ring_nf
lemma paper_of_best {m s : ℕ} (hb : Best m s 1) :
    Broom.HeadSize.IsPaperOptimalHead (m+1) (s+1) := by
  apply Broom.HeadSize.isPaperOptimalHead_iff.mpr
  have h1 := hb.1
  have h2 := hb.2.1
  refine ⟨by omega,by omega,?_⟩
  intro k h1 h2
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have hj : 1≤j := by omega
  rw [←score_one_paper hb.1,←score_one_paper hj]
  exact hb.2.2 j hj (by omega)
lemma unique_one {m s t : ℕ} (hs : Best m s 1) (ht : Best m t 1) : s=t := by
  have un := Broom.HeadSize.paper_optimum_existsUnique (n:=m+1) (by have := hs.1;have := hs.2.1;omega)
  exact Nat.succ_inj.mp (un.unique (paper_of_best hs) (paper_of_best ht))
lemma score_cont {m s : ℕ} (hs : 1≤s) (hsm : s≤m) {w : ℝ} (hw : 1≤w) :
    ContinuousAt (score m s) w := by
  have h0 : 0<w := by linarith
  have hs' : (1:ℝ)≤s := by exact_mod_cast hs
  have hm' : (s:ℝ)≤m := by exact_mod_cast hsm
  have den : 0<massDen m s w := by dsimp [massDen]; apply mul_pos <;> linarith
  exact (numer_deriv h0 (by linarith) (by linarith)).continuousAt.div
    (by unfold massDen;fun_prop) den.ne'

theorem first_tie {n : ℕ} (hn : 0<n) (nonempty : (lost n).Nonempty) :
    let x := firstWeight n
    Best n (optimal n 1) x ∧ 1<x ∧ ∃ j<n+1, j≠optimal n 1 ∧ Best n j x := by
  let x := firstWeight n
  let a := optimal n 1
  have hx : 1≤x := first_ge_one n
  have hbase : Best n a 1 := optimal_spec hn _
  have C (j : ℕ) (hj : 1≤j) (hm : j≤n) := score_cont hj hm hx
  have hwin : Best n a x := by
    refine ⟨hbase.1,hbase.2.1,?_⟩
    intro j hj hm
    by_contra! hl
    have lt1 : 1<x := lt_of_le_of_ne hx (fun e => by rw [←e] at hl;exact (not_lt_of_ge (hbase.2.2 j hj hm)) hl)
    have cont := (C j hj hm).tendsto.eventually_lt (C a hbase.1 hbase.2.1).tendsto hl
    obtain ⟨ε,eps,c⟩ := Metric.eventually_nhds_iff.mp cont
    let δ := min (ε/2) ((x-1)/2)
    have pos : 0<δ := lt_min (by linarith) (by linarith)
    have lb : 1≤x-δ := by linarith [min_le_right (ε/2) ((x-1)/2)]
    have dis : dist (x-δ) x<ε := by rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos pos];linarith [min_le_left (ε/2) ((x-1)/2)]
    have hL : x-δ∈lost n := ⟨lb,j,hj,hm,c dis⟩
    have fit : x≤x-δ := first_le hL
    linarith
  have existsOther : ∃ j<n+1,j≠a ∧ Best n j x := by
    apply Classical.byContradiction;intro hnot;push_neg at hnot
    have key (j : ℕ) (hj : j∈(Finset.Icc 1 n).erase a) : score n a x<score n j x := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
      obtain ⟨lo,up⟩ := Finset.mem_Icc.mp mem
      apply lt_of_le_of_ne (hwin.2.2 j lo up)
      intro eq; exact hnot j (by omega) ne ⟨lo,up,fun i l h => eq ▸ hwin.2.2 i l h⟩
    have allF : ∀ᶠ u in 𝓝 x, ∀ j∈(Finset.Icc 1 n).erase a,score n a u<score n j u := by
      apply (eventually_all_finset _).mpr
      intro j hj
      have mem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)
      exact (C a hbase.1 hbase.2.1).tendsto.eventually_lt (C j mem.1 mem.2).tendsto (key j hj)
    have clos : x∈closure (lost n) := by
      dsimp [x,firstWeight];rw [if_pos nonempty]
      exact csInf_mem_closure nonempty ⟨1,fun _ h => h.1⟩
    obtain ⟨u,⟨hU,hy⟩⟩ := ((mem_closure_iff_frequently.mp clos).and_eventually allF).exists
    obtain ⟨_,j,lo,up,bad⟩ := hU
    have ne : j≠a := by intro eq;subst j;exact lt_irrefl _ bad
    exact (not_lt_of_gt (hy j (Finset.mem_erase.mpr ⟨ne,Finset.mem_Icc.mpr ⟨lo,up⟩⟩))) bad
  obtain ⟨j,hj,ne,win⟩ := existsOther
  have strict : 1<x := lt_of_le_of_ne hx (fun eq => ne (unique_one (eq ▸ win) hbase))
  exact ⟨hwin,strict,j,hj,ne,win⟩

def init (n : ℕ) := optimal n 1
def jinit (n : ℕ) : ℝ := (n:ℝ)-(init n:ℝ)
def delta (m y w : ℝ) := Y m (y+1) w-Y m y w
def initGap (n : ℕ) := delta n (jinit n) 1
def alpha0 := sqrt (2*(1+0)*log 2)
lemma alphaPos : 0<alpha0 := by unfold alpha0; positivity

def other (n : ℕ) := if h : 0<n ∧ (lost n).Nonempty then
  Classical.choose (first_tie h.1 h.2).2.2 else 1
lemma other_valid : ∀ᶠ n : ℕ in atTop, 1<firstWeight n ∧
    Best n (init n) (firstWeight n) ∧ Best n (other n) (firstWeight n) ∧ (other n < init n) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),eventual_loss one_pos] with n hn hey
  have ex : (lost n).Nonempty := ⟨_,hey⟩
  have ne := (first_tie hn ex).2.2
  have h := Classical.choose_spec ne
  rw [show other n=Classical.choose ne by rw [other,dif_pos ⟨hn,ex⟩]]
  have l : Classical.choose ne ≤ init n := optimal_head_antitone (optimal_spec hn 1).1 (optimal_spec hn 1).2.1
    h.2.2.1 h.2.2.2.1 le_rfl (first_tie hn ex).2.1 (optimal_spec hn 1).2.2 h.2.2.2.2
  exact ⟨(first_tie hn ex).2.1,(first_tie hn ex).1,h.2.2,lt_of_le_of_ne l h.2.1⟩

lemma optimal_scale {s : ℕ→ℕ} {w : ℕ→ℝ} (small : Lim (fun i => w i/(i:ℝ)) 0)
    (win : ∀ᶠ i in atTop, 1≤w i ∧ Best i (s i) (w i)) :
    Lim (fun i => ((i:ℝ)-(s i:ℝ))*z i/i) alpha0 ∧
    Tendsto (fun i : ℕ => ((i:ℝ)-(s i:ℝ))) atTop atTop ∧ Tendsto (fun i => (s i:ℝ)) atTop atTop := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Lim (fun i => ((i:ℝ)-(s i:ℝ))*z i/i) alpha0 := handle_asymptotic le_rfl small win
  have e := z_over_m top
  have jM := h.div_atTop (ztop top)
  have frac : Lim (fun i => ((i:ℝ)-(s i:ℝ))/i) 0 := by
    apply jM.congr'
    filter_upwards [top.eventually_gt_atTop 0,(ztop top).eventually_gt_atTop 0] with i hi hz
    change ((i:ℝ)-(s i:ℝ))*z i/i/z i=_;field_simp;ring
  have sM : Lim (fun i => (s i:ℝ)/i) 1 := by
    have o := (tendsto_const_nhds (x:=(1:ℝ))).sub frac
    simp only [sub_zero] at o;apply o.congr'
    filter_upwards [top.eventually_gt_atTop 0] with i hi;change 1-((i:ℝ)-s i)/i=_;field_simp
  refine ⟨h,?_,?_⟩
  · have step (M : ℝ) : ∀ᶠ i : ℕ in atTop, M≤(i:ℝ)-(s i:ℝ) := by
      have a := e.const_mul M
      simp only [mul_zero] at a
      filter_upwards [a.eventually_lt h alphaPos,top.eventually_gt_atTop 0,(ztop top).eventually_gt_atTop 0] with i lt hi zi
      change M*(z i/i)<((i:ℝ)-(s i:ℝ))*z i/i at lt
      rw [mul_div_assoc] at lt
      exact (lt_of_mul_lt_mul_right lt (div_pos zi hi).le).le
    exact tendsto_atTop.mpr step
  · have half := sM.eventually (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num))
    apply tendsto_atTop_mono' atTop _ (top.const_mul_atTop (show 0<(1/2:ℝ) by norm_num))
    filter_upwards [half, top.eventually_gt_atTop 0] with i h hi
    exact ((lt_div_iff₀ hi).mp h).le

lemma initScale : Lim (fun i => jinit i*z i/i) alpha0 ∧
    Tendsto jinit atTop atTop ∧ Tendsto (fun i => (init i:ℝ)) atTop atTop := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply optimal_scale (w:=fun _=>1) ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop top)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with i hi using ⟨le_rfl,optimal_spec hi _⟩

/-- Almost all finite sizes have an adjacent first switch and equality of exactly those two scores. -/
theorem adjacent_first : ∀ᶠ n : ℕ in atTop, other n + 1 = init n ∧ delta n (jinit n) (firstWeight n)=0 := by
  have sc := optimal_scale (s:=other) first_sublinear (other_valid.mono fun i h => ⟨h.1.le,h.2.2.1⟩)
  filter_upwards [other_valid,sc.2.2.eventually_ge_atTop 2] with n h hp
  have hp' : 2≤other n := by exact_mod_cast hp
  have adj := HeavyJump.winners_adjacent (w:=firstWeight n) h.1.le h.2.2.1 h.2.1 hp' h.2.2.2.le
  have eq : other n+1=init n := by omega
  have e : score n (other n) (firstWeight n)=score n (init n) (firstWeight n) :=
    le_antisymm (h.2.2.1.2.2 _ h.2.1.1 h.2.1.2.1) (h.2.1.2.2 _ h.2.2.1.1 h.2.2.1.2.1)
  have eq' : (other n:ℝ)+1=(init n:ℝ) := by exact_mod_cast eq
  refine ⟨eq,?_⟩
  dsimp [delta,jinit];rw [Y_score,Y_score,show (n:ℝ)-((n-init n)+1)=(other n:ℝ) by linarith,
    show (n:ℝ)-(n-init n)=(init n:ℝ) by ring,e];ring
end HeavyMono.First
