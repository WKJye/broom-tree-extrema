import JumpSizeBounds
import Mathlib.Algebra.Order.Floor.Semiring

namespace HeavyJump
noncomputable section
open Real Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

private def N (m : ℕ) : ℝ := (m:ℝ)+1
private def L (m : ℕ) := log (N m)
private def trial (m : ℕ) := ⌊(N m)/(L m)^2⌋₊

private lemma nTop : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
private lemma lTop : Tendsto L atTop atTop := tendsto_log_atTop.comp nTop

private lemma test_fits : ∀ᶠ m : ℕ in atTop, 2≤trial m ∧ trial m≤m := by
  have v : Tendsto (fun m : ℕ => (L m)^2/N m) atTop (𝓝 0) := by
    simpa [L,Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp nTop
  filter_upwards [v.eventually_lt_const (by norm_num : (0:ℝ)<1/3),
    lTop.eventually_gt_atTop 2,eventually_ge_atTop (2:ℕ)] with m hbig hl hm
  have hn : 0<N m := by unfold N; positivity
  have hp : 0<(L m)^2 := by positivity
  have q : (2:ℝ) ≤ N m/(L m)^2 := by
    apply (le_div_iff₀ hp).mpr
    linarith only [(div_lt_iff₀ hn).mp hbig,sq_nonneg (L m)]
  have a : 2≤trial m := Nat.le_floor q
  have b := Nat.floor_le (div_nonneg hn.le hp.le)
  change (trial m:ℝ) ≤ N m/(L m)^2 at b
  have mm : (2:ℝ)≤m := by exact_mod_cast hm
  have l2 : 2≤(L m)^2 := by nlinarith [sq_nonneg (L m-2)]
  have le : N m/(L m)^2 ≤ (m:ℝ) := by
    apply (div_le_iff₀ hp).mpr
    unfold N
    linarith only [mul_le_mul_of_nonneg_left l2 (show 0≤(m:ℝ) by positivity),mm]
  exact ⟨a, by exact_mod_cast b.trans le⟩

private lemma trial_fraction : Tendsto (fun m => (trial m:ℝ)/N m) atTop (𝓝 0) := by
  have z : Tendsto (fun m => 1/(L m)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp lTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
  · exact Eventually.of_forall (fun m => by dsimp [N]; positivity)
  · filter_upwards [lTop.eventually_gt_atTop 1] with m h1
    have hn : 0<N m := by unfold N; positivity
    have hp : 0<(L m)^2 := by positivity
    have b := Nat.floor_le (div_nonneg hn.le hp.le)
    apply (div_le_iff₀ hn).mpr
    simpa [trial,div_eq_mul_inv,mul_comm] using b

private lemma trial_log : Tendsto (fun m => log (1+(trial m:ℝ))/L m) atTop (𝓝 1) := by
  have lsmall : Tendsto (fun m => log (L m)/L m) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp lTop
  have low : Tendsto (fun m => 1-2*(log (L m)/L m)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (lsmall.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [lTop.eventually_gt_atTop 1] with m hm
    have hn : 0<N m := by unfold N; positivity
    have hp : 0<L m := by linarith
    have q := Nat.lt_floor_add_one (N m/(L m)^2)
    have l := Real.log_le_log (div_pos hn (sq_pos_of_pos hp)) q.le
    rw [log_div hn.ne' (sq_pos_of_pos hp).ne',log_pow] at l
    have f : log (N m)=L m := rfl
    rw [f] at l
    change L m - (2:ℝ) * log (L m) ≤ log ((trial m:ℝ)+1) at l
    rw [add_comm (trial m:ℝ) 1] at l
    change 1-2*(log (L m)/L m) ≤ log (1+(trial m:ℝ))/L m
    apply (le_div_iff₀ hp).mpr
    have eq : (1-2*(log (L m)/L m))*L m = L m-2*log (L m) := by field_simp
    rw [eq]; exact l
  · filter_upwards [test_fits,lTop.eventually_gt_atTop 1] with m hf hm
    have b : (trial m:ℝ) ≤ m := by exact_mod_cast hf.2
    have lp : 0<L m := by linarith
    apply (div_le_one lp).mpr
    apply Real.log_le_log (by positivity)
    dsimp [N]
    linarith

private lemma test_strict {m s : ℕ} {w : ℝ} (hs : 2≤s) (hsm : s≤m)
    (hw : N m ≤ w) (ht : (s:ℝ)/(2*N m) + 2/(1+log w) +
      log 2*(w/N m+1/2)/log (1+(s:ℝ)) < 1/2) :
    C (N m) w < T s w := by
  let n := N m
  let g := 1+log w
  let l := log (1+(s:ℝ))
  let A := 1-log 2/l
  have sp : (2:ℝ)≤s := by exact_mod_cast hs
  have sm : (s:ℝ)≤m := by exact_mod_cast hsm
  have hn : 0<n := by dsimp [n,N]; positivity
  have hw1 : 1≤w := by dsimp [N] at hw; linarith
  have wp : 0<w := by linarith
  have gp : 0<g := by dsimp [g]; linarith [log_nonneg hw1]
  have lp : 0<l := log_pos (by linarith)
  have ap : 0<A := by
    apply sub_pos.mpr
    apply (div_lt_one lp).mpr
    apply log_lt_log (by norm_num) (by linarith)
  have ns : (s:ℝ)≤n := by dsimp [n,N]; linarith
  have mp : 0<(m:ℝ) := by linarith
  have needed : (w+s/2)*g + 2*n < A*(w+n/2)*g := by
    change (s:ℝ)/(2*n)+2/g+log 2*(w/n+1/2)/l < 1/2 at ht
    have a := mul_lt_mul_of_pos_right ht (mul_pos hn gp)
    have eq : ((s:ℝ)/(2*n)+2/g+log 2*(w/n+1/2)/l)*(n*g) =
        (s:ℝ)/2*g+2*n+(log 2/l)*(w+n/2)*g := by field_simp; ring
    rw [eq] at a
    dsimp [A]
    linarith only [a]
  have u := (entropy_average_bounds (s:=(m:ℝ)) (by linarith) hw1).2
  have e := HeavyMono.ell_upper (u:=w) (v:=w+(m:ℝ)) wp (by linarith)
  rw [add_sub_cancel_left] at e
  have maxE : E m w ≤ g+(m:ℝ)/w := by dsimp [g]; linarith only [e,u]
  have minE := (entropy_average_bounds (s:=(s:ℝ)) (by linarith) hw1).1
  have raw : (w+s/2)*((m:ℝ)/w) ≤ 2*n := by
    have eq : (w+s/2)*((m:ℝ)/w) = ((w+s/2)*(m:ℝ))/w := by ring
    rw [eq,div_le_iff₀ wp]
    have h1 : w+(s:ℝ)/2 ≤ 2*w := by linarith [hw,ns]
    dsimp [n,N] at *
    nlinarith only [mul_le_mul_of_nonneg_right h1 mp.le,wp.le]
  have hp : 0<w+(s:ℝ)/2 := by linarith
  have hnp : 0<w+n/2 := by linarith
  have high := mul_le_mul_of_nonneg_left maxE hp.le
  have low := mul_le_mul_of_nonneg_left minE (mul_pos ap hnp).le
  change A*(w+n/2)*g ≤ A*(w+n/2)*E s w at low
  have cmp : (w+s/2)*E m w < A*(w+n/2)*E s w := by linarith only [high,raw,needed,low]
  have eqC : C (N m) w = E m w/(w+n/2) := by
    dsimp [C,E,n,N]; simp only [add_sub_cancel_right,div_div]
  have eqT : T s w = A*E s w/(w+s/2) * ((s:ℝ)/((s:ℝ)-1)) := by
    change A*H s w/(((s:ℝ)-1)*(w+(s:ℝ)/2)) = A*(H s w/(s:ℝ))/(w+(s:ℝ)/2)*((s:ℝ)/((s:ℝ)-1))
    have sn : (s:ℝ)≠0 := by linarith
    have sn1 : (s:ℝ)-1≠0 := by linarith
    field_simp [sn,sn1,hp.ne'] <;> ring
  rw [eqC,eqT]
  have bound : E m w/(w+n/2) < A*E s w/(w+s/2) := by
    apply (div_lt_div_iff₀ hnp hp).mpr
    linarith only [cmp]
  refine bound.trans_le ?_
  apply le_mul_of_one_le_right _ _
  · exact div_nonneg (mul_nonneg ap.le (le_trans gp.le minE)) hp.le
  · apply (one_le_div (by linarith : 0<(s:ℝ)-1)).mpr
    linarith

private lemma last_lower_constant {α : ℝ} (ap : 0<α) (ac : α<1/(2*log 2)) :
    ∀ᶠ m : ℕ in atTop, α*N m*L m < last m := by
  let W := fun m => α*N m*L m
  have wp : ∀ᶠ m : ℕ in atTop, N m ≤ W m := by
    filter_upwards [lTop.eventually_ge_atTop (1/α)] with m hm
    have le := (div_le_iff₀ ap).mp hm
    have hn : 0 < N m := by dsimp [N]; positivity
    have t := mul_le_mul_of_nonneg_right le hn.le
    dsimp [W]; linarith only [t]
  have wt : Tendsto W atTop atTop := tendsto_atTop_mono' _ wp nTop
  have logwt := Real.tendsto_log_atTop.comp wt
  have wt1 : Tendsto (fun m => log (W m)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ logwt
  have z : Tendsto (fun m => 2/(1+log (W m))) atTop (𝓝 0) := by
    simpa only [add_comm] using (tendsto_const_nhds.div_atTop wt1 :
      Tendsto (fun m => 2/(log (W m)+1)) atTop (𝓝 0))
  have q : Tendsto (fun m => (α + (1/2)/L m)/(log (1+(trial m:ℝ))/L m)) atTop (𝓝 α) := by
    simpa using ((tendsto_const_nhds (x:=α)).add (tendsto_const_nhds.div_atTop lTop :
      Tendsto (fun m => (1/2:ℝ)/L m) atTop (𝓝 0))).div trial_log one_ne_zero
  have r := ((trial_fraction.div_const 2).add z).add (q.const_mul (log 2))
  have v : Tendsto (fun m => (trial m:ℝ)/(2*N m)+2/(1+log (W m))+
      log 2*(W m/N m+1/2)/log (1+(trial m:ℝ))) atTop (𝓝 (log 2*α)) := by
    apply (show Tendsto _ _ (𝓝 (log 2*α)) by simpa using r).congr'
    filter_upwards [lTop.eventually_gt_atTop 1,test_fits] with m hm hf
    have n0 : N m≠0 := by dsimp [N]; positivity
    have l0 : L m≠0 := by linarith
    have ep : (2:ℝ)≤trial m := by exact_mod_cast hf.1
    have s0 : log (1+(trial m:ℝ))≠0 := (log_pos (by linarith)).ne'
    dsimp [W]
    field_simp [n0,l0,s0] <;> ring
  have c : 0<log 2 := log_pos (by norm_num)
  have lt : log 2*α < 1/2 := by
    linarith only [(lt_div_iff₀ (mul_pos two_pos c)).mp ac]
  filter_upwards [v.eventually_lt_const lt,wp,test_fits,eventually_ge_atTop (4:ℕ)] with m h hw fit hm
  have bad := test_strict fit.1 fit.2 hw h
  obtain ⟨hl,hc,_⟩ := last_spec hm
  have wh : 1≤W m := by
    have p : 1≤N m := by simp [N]
    exact p.trans hw
  have lost := (competition wh fit.1 fit.2).2.not.mpr (not_le_of_gt bad)
  rcases lt_trichotomy (W m) (last m) with hlt|heq|hgt
  · exact hlt
  · rw [heq] at lost
    exact False.elim (lost (hc.2.2 _ (by omega) fit.2))
  · exact False.elim (lost (after_terminal hc hl hgt fit.1 fit.2).le)

/-- Sharp first-order asymptotic of the actual last transition, n=m+1. -/
theorem last_sharp :
    Tendsto (fun m : ℕ => last m / (((m:ℝ)+1)*log ((m:ℝ)+1))) atTop (𝓝 (1/(2*log 2))) := by
  have cp : 0 < 1/(2*log 2) := by positivity
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let b := (max 0 a+1/(2*log 2))/2
    have ma : max 0 a < 1/(2*log 2) := max_lt cp ha
    have bp : 0<b := by dsimp [b]; linarith only [le_max_left (0:ℝ) a,cp]
    have ba : a<b := by dsimp [b]; linarith only [le_max_right (0:ℝ) a,ma]
    have bh : b<1/(2*log 2) := by dsimp [b]; linarith only [ma]
    filter_upwards [last_lower_constant bp bh,lTop.eventually_gt_atTop 0] with m h hl
    have hn : 0<N m := by dsimp [N]; positivity
    change a < last m/(N m*L m)
    apply (lt_div_iff₀ (mul_pos hn hl)).mpr
    linarith only [mul_lt_mul_of_pos_right ba (mul_pos hn hl),h]
  · intro a ha
    filter_upwards [last_upper_constant ha,lTop.eventually_gt_atTop 0] with m h hl
    have hn : 0<N m := by dsimp [N]; positivity
    change last m/(N m*L m)<a
    apply (div_lt_iff₀ (mul_pos hn hl)).mpr
    change last m < a*N m*L m at h
    linarith only [h]

end
end HeavyJump
