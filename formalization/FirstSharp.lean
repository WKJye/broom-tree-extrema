import FirstDifference
noncomputable section
open Real Set Filter
open scoped Topology Classical
namespace HeavyMono.First

def curvature (n : ℕ) := (initGap n-delta n (jinit n-1) 1)*(n:ℝ)^2/z n^3
lemma naturalTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
lemma eventually_geo : ∀ᶠ n : ℕ in atTop, 1≤jinit n ∧ jinit n+3≤n := by
  filter_upwards [initScale.2.1.eventually_ge_atTop 1,initScale.2.2.eventually_ge_atTop 3] with n l h
  dsimp [jinit] at *; exact ⟨l,by linarith⟩
lemma alpha_square : alpha0^2=2*cc := by
  unfold alpha0 cc;rw [sq_sqrt (by positivity)];ring
lemma curvature_limit : Lim curvature (1/alpha0) := by
  have p : ∀ᶠ n : ℕ in atTop,∃ c : ℝ, c∈Icc (jinit n-1) (jinit n+1) ∧
    initGap n-delta n (jinit n-1) 1=Yjj n c 1 := by
    filter_upwards [eventually_geo] with n h
    obtain ⟨c,hc,eq⟩ := curved_mvt (m:=(n:ℝ)) (a:=jinit n-1) (b:=jinit n)
      (by linarith [h.1]) (by linarith [h.2]) (by linarith) (le_rfl : (1:ℝ)≤1)
    exact ⟨c,hc,by simpa [initGap] using eq⟩
  obtain ⟨y,hy⟩ := eventually_choose_pair p
  have w : ∀ᶠ n : ℕ in atTop, (1:ℝ)≤1 ∧ 1≤1*z n := by
    filter_upwards [(ztop naturalTop).eventually_ge_atTop 1] with n h using ⟨le_rfl,by simpa using h⟩
  have r := near_regime one_pos (hy.mono (fun n v=>v.1)) w
  have a := r.YjjScaled
  have ap := alphaPos
  have e : 2*cc/alpha0^3=1/alpha0 := by rw [←alpha_square];field_simp;ring
  rw [e] at a;apply a.congr'
  filter_upwards [hy] with n h
  dsimp [curvature];rw [h.2]

lemma secant_factor {w : ℕ→ℝ} {K : ℝ} (hK : 0<K)
    (hw : ∀ᶠ n : ℕ in atTop, 1≤w n ∧ w n≤K*z n) :
    ∃ k : ℕ→ℝ, Lim k 1 ∧ ∀ᶠ n : ℕ in atTop,
    (initGap n-delta n (jinit n) (w n))*(n:ℝ)^2=(w n-1)*L n*k n := by
  have p : ∀ᶠ n : ℕ in atTop, ∃ p : ℝ×ℝ, p.1∈Icc (jinit n) (jinit n+1) ∧
    p.2∈Icc 1 (w n) ∧ delta n (jinit n) (w n)-initGap n=(w n-1)*Yjw n p.1 p.2 := by
    filter_upwards [eventually_geo,hw] with n h hww
    exact mixed_mvt (by linarith [h.1]) (by linarith [h.2]) hww.1
  obtain ⟨v,hv⟩ := eventually_choose_pair p
  have near := hv.mono (fun n p => And.intro (show jinit n-1≤(v n).1 by linarith [p.1.1]) p.1.2)
  have r := near_regime hK near ((hv.and hw).mono (fun n h=> ⟨h.1.2.1.1,h.1.2.1.2.trans h.2.2⟩))
  have lim := r.YjwLimit.neg
  simp only [neg_neg] at lim
  refine ⟨_,lim,?_⟩
  filter_upwards [hv,naturalTop.eventually_gt_atTop 1] with n p hn
  have lp : 0<L n := log_pos hn
  change _ = _*(-(Yjw n (v n).1 (v n).2*(n:ℝ)^2/L n))
  rw [show initGap n-delta n (jinit n) (w n)= -((w n-1)*Yjw n (v n).1 (v n).2) by linarith only [p.2.2]]
  field_simp [lp.ne'];ring

lemma gap_cap : ∀ᶠ n : ℕ in atTop, initGap n*(n:ℝ)^2≤curvature n*z n^3 := by
  filter_upwards [stableSigns,(ztop naturalTop).eventually_gt_atTop 0] with n h hp
  dsimp [curvature];rw [div_mul_cancel₀ _ (pow_ne_zero 3 hp.ne')]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg h.2.le (sq_nonneg (n:ℝ))]

lemma loss_of_delta {n : ℕ} {w : ℝ} (hn : 0<n) (hs : 2 ≤ init n) (hw : 1≤w)
    (hg : delta n (jinit n) w<0) : w∈lost n := by
  have best : Best n (init n) 1 := optimal_spec hn _
  refine ⟨hw,init n-1,by omega,by have := best.2.1;omega,?_⟩
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  unfold delta jinit at hg
  rw [Y_score,Y_score,sub_sub_cancel,show (n:ℝ)-(n-init n+1)=(init n:ℝ)-1 by ring] at hg
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  exact lt_of_mul_lt_mul_left (sub_neg.mp hg) pos.le

lemma first_sqrt_bound : ∃ K>0,∀ᶠ n : ℕ in atTop, 1≤firstWeight n ∧ firstWeight n≤K*z n := by
  let t := 1+1/alpha0
  have ap := alphaPos
  have tp : 0<t := by dsimp [t];positivity
  let w := fun n : ℕ => 1+t*z n
  have bound : ∀ᶠ n : ℕ in atTop, 1≤w n ∧ w n≤(1+t)*z n := by
    filter_upwards [(ztop naturalTop).eventually_ge_atTop 1] with n hn
    dsimp [w];constructor <;> nlinarith only [hn,mul_pos tp (by linarith : 0<z n)]
  obtain ⟨k,kl,eq⟩ := secant_factor (by linarith : 0<1+t) bound
  have b := kl.const_mul t
  rw [mul_one] at b
  have cmp := curvature_limit.eventually_lt b (by dsimp [t];linarith)
  refine ⟨1+t,by linarith,?_⟩
  filter_upwards [cmp,gap_cap,eq,bound,naturalTop.eventually_gt_atTop 1,initScale.2.2.eventually_ge_atTop 2] with n lt cap e hw hn hs
  have lp : 0<L n := log_pos hn
  have zp : 0<z n := sqrt_pos.mpr lp
  have zz : z n^2=L n := sq_sqrt lp.le
  change curvature n<t*k n at lt
  have cap' := cap.trans_lt (mul_lt_mul_of_pos_right lt (pow_pos zp 3))
  change (initGap n-delta n (jinit n) (w n))*(n:ℝ)^2=(1+t*z n-1)*L n*k n at e
  rw [←zz] at e
  have negprod : delta n (jinit n) (w n)*(n:ℝ)^2<0 := by nlinarith only [e,cap']
  have neg : delta n (jinit n) (w n)<0 := neg_of_mul_neg_left negprod (sq_nonneg _)
  have lost := loss_of_delta (n:=n) (by exact_mod_cast (show 0<(n:ℝ) by linarith)) (by exact_mod_cast hs) hw.1 neg
  exact ⟨first_ge_one n,(first_le lost).trans hw.2⟩

theorem first_fine_equivalence : Lim (fun n : ℕ =>
    (firstWeight n-1)/(initGap n*(n:ℝ)^2/L n)) 1 := by
  obtain ⟨K,hK,bd⟩ := first_sqrt_bound
  obtain ⟨k,kl,eq⟩ := secant_factor hK bd
  have lim := kl.inv₀ (by norm_num : (1:ℝ)≠0)
  simp only [inv_one] at lim; apply lim.congr'
  filter_upwards [eq,adjacent_first,other_valid,kl.eventually (lt_mem_nhds zero_lt_one),naturalTop.eventually_gt_atTop 1] with n e adj v kp hn
  have lp : 0<L n := log_pos hn
  have fp := sub_pos.mpr v.1
  rw [adj.2,sub_zero] at e
  rw [e];field_simp [lp.ne',fp.ne',kp.ne'] <;> ring

/-- The normalized displacement is eventually bounded by a sequence converging to one. -/
theorem first_sharp_upper : ∃ b : ℕ→ℝ, Lim b 1 ∧
    ∀ᶠ n : ℕ in atTop,(firstWeight n-1)*alpha0/z n≤b n := by
  obtain ⟨K,hK,bd⟩ := first_sqrt_bound
  obtain ⟨k,kl,eq⟩ := secant_factor hK bd
  have ap := alphaPos
  have lim := (curvature_limit.mul_const alpha0).div kl (by norm_num)
  have one : (1/alpha0*alpha0)/1=1 := by field_simp
  rw [one] at lim
  refine ⟨_,lim,?_⟩
  filter_upwards [eq,adjacent_first,gap_cap,kl.eventually (lt_mem_nhds zero_lt_one),naturalTop.eventually_gt_atTop 1] with n e adj cap kp hn
  have lp : 0<L n := log_pos hn
  have zp : 0<z n := sqrt_pos.mpr lp
  have zz : z n^2=L n := sq_sqrt lp.le
  rw [adj.2,sub_zero] at e
  rw [e,←zz] at cap
  have lower : (firstWeight n-1)*k n≤curvature n*z n := by
    apply le_of_mul_le_mul_right (a:=z n^2) _ (sq_pos_of_pos zp)
    nlinarith only [cap]
  change (firstWeight n-1)*alpha0/z n≤curvature n*alpha0/k n
  apply (div_le_div_iff₀ zp kp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right lower ap.le]
end HeavyMono.First
