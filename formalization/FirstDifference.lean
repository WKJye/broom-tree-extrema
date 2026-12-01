import FirstTie
noncomputable section
open Real Set Filter
open scoped Topology Classical
namespace HeavyMono.First

lemma mvt_pair {f fp : ℝ→ℝ} {a b : ℝ} (hab : a<b)
    (d : ∀ x∈Icc a b,HasDerivAt f (fp x) x) :
    ∃ c∈Ioo a b, f b-f a=(b-a)*fp c := by
  obtain ⟨c,mem,eq⟩ := exists_hasDerivAt_eq_slope f fp hab
    (fun x h => (d x h).continuousAt.continuousWithinAt) (fun x h => d x ⟨h.1.le,h.2.le⟩)
  exact ⟨c,mem,by rw [eq];field_simp [(sub_pos.mpr hab).ne']⟩

lemma geo {m y w : ℝ} (lo : 0≤y) (hi : y+1≤m) (hw : 1≤w) :
    0<m ∧ 1≤S m y ∧ D y≠0 ∧ base m y w≠0 := by
  dsimp [S,D,base]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma mixed_mvt {m y w : ℝ} (lo : 0≤y) (hi : y+2≤m) (hw : 1≤w) :
    ∃ p : ℝ×ℝ, p.1∈Icc y (y+1) ∧ p.2∈Icc 1 w ∧
    delta m y w-delta m y 1=(w-1)*Yjw m p.1 p.2 := by
  rcases hw.eq_or_lt with e|ltw
  · subst w; exact ⟨(y,1),⟨le_rfl,by linarith⟩,⟨le_rfl,le_rfl⟩,by simp⟩
  have d (x : ℝ) (hx : x∈Icc y (y+1)) := by
    obtain ⟨_,hs,hd,hb⟩ := geo (m:=m) (y:=x) (lo.trans hx.1) (by linarith [hx.2]) hw
    obtain ⟨_,_,_,hb1⟩ := geo (m:=m) (y:=x) (lo.trans hx.1) (by linarith [hx.2]) (le_rfl : 1≤(1:ℝ))
    exact (dYj hs hw hd hb).sub (dYj hs le_rfl hd hb1)
  obtain ⟨c,hc,eq⟩ := mvt_pair (show y<y+1 by linarith) d
  have d2 (v : ℝ) (hv : v∈Icc 1 w) := by
    obtain ⟨hm,hs,hd,hb⟩ := geo (m:=m) (y:=c) (lo.trans hc.1.le) (by linarith [hc.2]) hv.1
    exact dYjw hm hs hv.1 hd hb
  obtain ⟨v,hv,eq2⟩ := mvt_pair ltw d2
  refine ⟨(c,v),⟨hc.1.le,hc.2.le⟩,⟨hv.1.le,hv.2.le⟩,?_⟩
  dsimp [delta] at *;rw [show y+1-y=1 by ring,one_mul] at eq
  linarith only [eq,eq2]

lemma delta_deriv {m y w : ℝ} (lo : 0≤y) (hi : y+2≤m) (hw : 1≤w) :
    HasDerivAt (fun x=>delta m x w) (Yj m (y+1) w-Yj m y w) y := by
  obtain ⟨_,hs,hd,hb⟩ := geo lo (by linarith : y+1≤m) hw
  obtain ⟨_,hs',hd',hb'⟩ := geo (by linarith : 0≤y+1) (by linarith : (y+1)+1≤m) hw
  convert ((dYj hs' hw hd' hb').comp y ((hasDerivAt_id y).add_const 1)).sub (dYj hs hw hd hb) using 1
  ring

lemma curved_mvt {m a b w : ℝ} (lo : 0≤a) (hi : b+2≤m) (hab : a≤b) (hw : 1≤w) :
    ∃ c∈Icc a (b+1),delta m b w-delta m a w=(b-a)*Yjj m c w := by
  rcases hab.eq_or_lt with e|ltb
  · subst b; exact ⟨a,⟨le_rfl,by linarith⟩,by simp⟩
  obtain ⟨x,hx,e⟩ := mvt_pair ltb (fun t (ht : t∈Icc a b) => delta_deriv (m:=m) (lo.trans ht.1) (by linarith [ht.2]) hw)
  have d (v : ℝ) (hv : v∈Icc x (x+1)) := by
    obtain ⟨_,hs,hd,hb⟩ := geo (m:=m) (y:=v) (by linarith [hx.1,hv.1]) (by linarith [hx.2,hv.2]) hw
    exact dYjj hs hw hd hb
  obtain ⟨c,hc,eq⟩ := mvt_pair (show x<x+1 by linarith) d
  rw [show x+1-x=1 by ring,one_mul] at eq
  exact ⟨c,⟨by linarith [hx.1,hc.1],by linarith [hx.2,hc.2]⟩,e.trans (by rw [eq])⟩

lemma near_regime {y w : ℕ→ℝ} {C K : ℝ} (hK : 0<K)
    (close : ∀ᶠ n : ℕ in atTop, jinit n-C≤y n ∧ y n≤jinit n+C)
    (ww : ∀ᶠ n : ℕ in atTop, 1≤w n ∧ w n≤K*z n) : Regime (fun n:ℕ=>(n:ℝ)) y w alpha0 := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have baseL := initScale.1
  have small := z_over_m top
  have ls := baseL.sub (small.const_mul (C+1))
  have us := baseL.add (small.const_mul (C+1))
  simp only [mul_zero,sub_zero,add_zero] at ls us
  refine ⟨top,alphaPos,tendsto_of_tendsto_of_tendsto_of_le_of_le' ls us ?_ ?_,?_,K,hK,ww.mono (fun n h => h.2)⟩
  · filter_upwards [close,top.eventually_gt_atTop 0,(ztop top).eventually_gt_atTop 0] with n h hn hz
    dsimp [D];field_simp [hn];apply div_le_div_of_nonneg_right _ hn.le; nlinarith only [mul_nonneg (by linarith [h.1] : 0≤y n+1-jinit n+(C+1)) hz.le]
  · filter_upwards [close,top.eventually_gt_atTop 0,(ztop top).eventually_gt_atTop 0] with n h hn hz
    dsimp [D];field_simp [hn];apply div_le_div_of_nonneg_right _ hn.le; nlinarith only [mul_nonneg (by linarith [h.2] : 0≤jinit n+(C+1)-(y n+1)) hz.le]
  · filter_upwards [close,ww,initScale.2.1.eventually_ge_atTop C,initScale.2.2.eventually_ge_atTop (C+1)] with n h u l s
    dsimp [S,jinit] at *; exact ⟨by linarith [h.1],by linarith [h.2],u.1⟩

lemma eventually_choose_pair {β : Type*} [Nonempty β] {p : ℕ→β→Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∃ b,p n b) : ∃ f : ℕ→β,∀ᶠ n : ℕ in atTop,p n (f n) := by
  let f := fun n => if v : ∃ b,p n b then Classical.choose v else Classical.ofNonempty
  exact ⟨f,h.mono (fun n hn => by dsimp [f];rw [dif_pos hn];exact Classical.choose_spec hn)⟩

lemma stableSigns : ∀ᶠ n : ℕ in atTop, 0 < initGap n ∧ delta n (jinit n-1) 1<0 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),initScale.2.1.eventually_ge_atTop 2,
    initScale.2.2.eventually_ge_atTop 2] with n hn hj hs
  have best : Best n (init n) 1 := optimal_spec hn _
  have l : 2 ≤ init n := by exact_mod_cast hs
  have j : init n+1≤n := by dsimp [jinit] at hj;exact_mod_cast (show (init n:ℝ)+1≤n by linarith)
  have strict (k : ℕ) (h1 : 1≤k) (h2 : k≤n) (ne : k≠init n) :
      score n (init n) 1<score n k 1 := by
    apply lt_of_le_of_ne (best.2.2 k h1 h2); intro e
    exact ne (unique_one ⟨h1,h2,fun i l u => e ▸ best.2.2 i l u⟩ best)
  have le := strict (init n-1) (by omega) (by omega) (by omega)
  have ge := strict (init n+1) (by omega) j (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at le
  rw [Nat.cast_add,Nat.cast_one] at ge
  have N : 0<(n:ℝ) := by exact_mod_cast hn
  unfold initGap delta jinit; simp only [Y_score]
  simp only [sub_sub_cancel]
  rw [show (n:ℝ)-(n-init n+1)=(init n:ℝ)-1 by ring,
      show (n:ℝ)-(n-init n-1+1)=(init n:ℝ) by ring,
      show (n:ℝ)-(n-init n-1)=(init n:ℝ)+1 by ring]
  exact ⟨sub_pos.mpr (mul_lt_mul_of_pos_left le N),sub_neg.mpr (mul_lt_mul_of_pos_left ge N)⟩
end HeavyMono.First
