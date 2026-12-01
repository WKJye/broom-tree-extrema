import RootStep
import LatticePhase
noncomputable section
open Real Set Filter
open scoped Topology Classical
namespace HeavyMono.First

def phase (n : ℕ) := jinit n-rootHandle n
def normalizedFirst (n : ℕ) := (firstWeight n-1)*alpha0/z n
lemma phase_interval : ∀ᶠ n : ℕ in atTop,0<phase n ∧ phase n<1 := by
  filter_upwards [root_valid] with n h;dsimp [phase];exact ⟨by linarith [h.2.1],by linarith [h.1]⟩

lemma phase_approx : Lim (fun n=>normalizedFirst n-phase n) 0 := by
  have ex : ∀ᶠ n : ℕ in atTop,∃ c∈Icc (jinit n-1) (jinit n+1),
      initGap n=phase n*Yjj n c 1 := by
    filter_upwards [root_valid,root_geo,eventually_geo] with n v b g
    obtain ⟨c,hc,eq⟩ := curved_mvt b.1 (by linarith [g.2] : jinit n+2≤n) v.2.1.le (le_rfl : 1≤(1:ℝ))
    rw [v.2.2,sub_zero] at eq
    exact ⟨c,⟨v.1.le.trans hc.1,hc.2⟩,eq⟩
  obtain ⟨c,hc⟩ := eventually_choose_pair ex
  have r := near_regime_one (hc.mono (fun n h=>h.1))
  have h := (first_fine_equivalence.mul r.YjjScaled).mul_const alpha0
  have ap := alphaPos
  have e : 1*(2*cc/alpha0^3)*alpha0=1 := by rw [←alpha_square];field_simp;ring
  rw [e] at h
  let f := fun n : ℕ => ((firstWeight n-1)/(initGap n*(n:ℝ)^2/L n))*(Yjj n (c n) 1*(n:ℝ)^2/z n^3)*alpha0
  have ff : Lim f 1 := h
  have fd := (ff.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs
  simp only [sub_self,abs_zero] at fd
  have lim : Lim (fun n=>|normalizedFirst n-phase n|) 0 := by
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ fd
    filter_upwards [hc,phase_interval,stableSigns,naturalTop.eventually_gt_atTop 1] with n p hi s lt
    have lp : 0<L n := log_pos lt
    have zp : 0<z n := sqrt_pos.mpr lp
    have zz : z n^2=L n := sq_sqrt lp.le
    have mp : 0<(n:ℝ) := by linarith
    have gap := s.1
    have exactF : normalizedFirst n = phase n*f n := by
      dsimp [normalizedFirst,f]
      rw [←zz];field_simp [mp.ne',zp.ne',gap.ne']
      linear_combination (firstWeight n-1)*alpha0*((n:ℝ)^2*z n^3)*p.2
    change _≤|f n-1|
    rw [exactF,show phase n*f n-phase n=phase n*(f n-1) by ring,abs_mul,abs_of_pos hi.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hi.2.le (abs_nonneg (f n-1))
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr lim

/-- The cluster set of the actual normalized first-switch weights equals the entire unit interval. -/
theorem first_cluster_set : {x | MapClusterPt x atTop normalizedFirst}=Icc 0 1 := by
  let k := fun n : ℕ=>n-init n
  have kEq : ∀ᶠ n : ℕ in atTop,(k n:ℝ)=jinit n := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact Nat.cast_sub (optimal_spec hn 1).2.1
  have br : ∀ᶠ n in atTop,(k n:ℝ)-1<rootHandle n ∧ rootHandle n<k n := by
    filter_upwards [kEq,root_valid] with n e h;rw [e];exact ⟨h.1,h.2.1⟩
  have full := lattice_cluster root_top root_steps br
  have near : Lim (fun n=>normalizedFirst n-((k n:ℝ)-rootHandle n)) 0 := by
    apply phase_approx.congr';filter_upwards [kEq] with n e;rw [e];rfl
  have neg := near.neg
  simp only [neg_sub,neg_zero] at neg
  rw [←full]
  ext x
  exact ⟨cluster_near neg,cluster_near near⟩
/-- Normalization using the total number n+1 of leaves instead of the light-leaf count. -/
theorem first_cluster_total :
    {x | MapClusterPt x atTop (fun n : ℕ=>(firstWeight n-1)/sqrt (log ((n:ℝ)+1)/(2*log 2)))}=Icc 0 1 := by
  let u := fun n : ℕ=>(firstWeight n-1)/sqrt (log ((n:ℝ)+1)/(2*log 2))
  have r := step_rates (m:=fun n : ℕ=>(n:ℝ)+1) (Eventually.of_forall (fun n=>⟨by dsimp;linarith,le_rfl⟩))
  have rel := r.2.2.2.inv₀ (by norm_num)
  simp only [inv_div,inv_one] at rel
  obtain ⟨b,bl,cap⟩ := first_sharp_upper
  have lim := ((rel.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs).const_mul 2
  simp only [sub_self,abs_zero,mul_zero] at lim
  have near : Lim (fun n=>u n-normalizedFirst n) 0 := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ lim
    filter_upwards [cap,bl.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
      (ztop naturalTop).eventually_gt_atTop 0,(ztop r.1).eventually_gt_atTop 0,
      naturalTop.eventually_gt_atTop 1] with n c bt zp zz hp
    have ap := alphaPos
    have pos : 0≤normalizedFirst n := div_nonneg (mul_nonneg (sub_nonneg.mpr (first_ge_one n)) ap.le) zp.le
    have bound : normalizedFirst n≤2 := c.trans bt.le
    have e : u n = normalizedFirst n*(z n/z ((n:ℝ)+1)) := by
      dsimp only [u,normalizedFirst]
      rw [sqrt_div (log_pos (by linarith : 1<(n:ℝ)+1)).le,show sqrt (2*log 2)=alpha0 by dsimp [alpha0];norm_num]
      change (firstWeight n-1)/(z ((n:ℝ)+1)/alpha0)=_
      field_simp [zp.ne',zz.ne',ap.ne']
    change |u n-normalizedFirst n|≤2*|z n/z ((n:ℝ)+1)-1|
    rw [e,show normalizedFirst n*(z n/z ((n:ℝ)+1))-normalizedFirst n=normalizedFirst n*(z n/z ((n:ℝ)+1)-1) by ring,
      abs_mul,abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)
  have rev := near.neg
  simp only [neg_sub,neg_zero] at rev
  rw [←first_cluster_set];ext x
  exact ⟨cluster_near rev,cluster_near near⟩
end HeavyMono.First
