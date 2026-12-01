import HandleLimit

noncomputable section
open Real Set Filter
open scoped Topology
namespace HeavyMono.First

def trialGap (m : ℕ) (α : ℝ) : ℕ := ⌊α*(m:ℝ)/z m⌋₊
def trialHead (m : ℕ) (α : ℝ) : ℕ := m-trialGap m α
def Best (m s : ℕ) (w : ℝ) := 1≤s ∧ s≤m ∧ ∀ j : ℕ,1≤j → j≤m → score m s w≤score m j w

lemma trial_feasible {α : ℝ} (ha : 0<α) :
    ∀ᶠ n : ℕ in atTop, trialGap n α<n ∧ 1≤trialHead n α ∧ trialHead n α≤n := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(ztop top).eventually_gt_atTop α, eventually_ge_atTop (1:ℕ)] with n hz hn
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have zp : 0<z n := ha.trans hz
  have cap : (trialGap n α:ℝ) ≤ α*(n:ℝ)/z n := Nat.floor_le (by positivity)
  have hlt : α*(n:ℝ)/z n < n := (div_lt_iff₀ zp).mpr (by nlinarith only [mul_lt_mul_of_pos_right hz n0])
  have hg : trialGap n α<n := by exact_mod_cast cap.trans_lt hlt
  dsimp [trialHead]; omega

lemma trial_X {α : ℝ} (ha : 0<α) :
    Tendsto (fun n : ℕ => X n (trialHead n α)) atTop (𝓝 α) := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have err := z_over_m top
  have bounds : ∀ᶠ n : ℕ in atTop, α≤X n (trialHead n α) ∧ X n (trialHead n α)≤α+z n/n := by
    filter_upwards [trial_feasible ha,(ztop top).eventually_gt_atTop 0, top.eventually_gt_atTop 0] with n hg zp np
    have floor := Nat.floor_le (show 0≤α*(n:ℝ)/z n by positivity)
    have ceil := Nat.lt_floor_add_one (α*(n:ℝ)/z n)
    have lo := (le_div_iff₀ zp).mp floor
    have hi := (div_lt_iff₀ zp).mp ceil
    change (trialGap n α:ℝ)*z n≤α*n at lo
    change α*n<((trialGap n α:ℝ)+1)*z n at hi
    dsimp [X,j,trialHead]; rw [Nat.cast_sub hg.1.le]
    constructor
    · apply (le_div_iff₀ np).mpr; nlinarith only [hi]
    · apply (div_le_iff₀ np).mpr
      have nn : z n/n*n=z n := div_mul_cancel₀ _ np.ne'
      nlinarith only [lo,nn]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (bounds.mono fun _ h => h.1)
    (bounds.mono fun _ h => h.2)
  simpa using (tendsto_const_nhds (x:=α)).add err

/-- Every minimizing handle has the same asymptotic length, including ties. Here m=n−1 and
s is the light head count, so m−s is the handle length. W/m may tend to any finite v≥0. -/
theorem handle_asymptotic {s : ℕ→ℕ} {w : ℕ→ℝ} {v : ℝ} (hv : 0≤v)
    (hw : Tendsto (fun n => w n/(n:ℝ)) atTop (𝓝 v))
    (valid : ∀ᶠ n in atTop, 1≤w n ∧ Best n (s n) (w n)) :
    Tendsto (fun n : ℕ => ((n:ℝ)-(s n:ℝ))*sqrt (log n)/(n:ℝ))
      atTop (𝓝 (sqrt (2*(1+v)*log 2))) := by
  let α := sqrt (2*(1+v)*cc)
  have kpos : 0<2*(1+v)*cc := mul_pos (by linarith) ccpos
  have hp : 0<α := sqrt_pos.mpr kpos
  have h2 : α^2=2*(1+v)*cc := sq_sqrt kpos.le
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let t := fun n => trialHead n α
  have hvT : ∀ᶠ n : ℕ in atTop, 1≤(t n:ℝ) := (trial_feasible hp).mono (fun n h => by exact_mod_cast h.2.1)
  have Bl := B_lim top hw hv hp hvT (trial_X hp) h2
  have aq := Aq_lim top hw
  have al := ((tendsto_const_nhds (x:=(2:ℝ))).mul aq.2).mul aq.1
  rw [←h2] at al
  have dom : ∀ᶠ n : ℕ in atTop, 0<X n (s n) ∧
      (X n (s n))^2+2*Q n (w n)*A n ≤ B n (t n) (w n)*X n (s n) := by
    filter_upwards [valid,trial_feasible hp,top.eventually_gt_atTop 1] with n hn hT hm
    have hs1 : 1≤(s n:ℝ) := by exact_mod_cast hn.2.1
    have hs2 : (s n:ℝ)≤n := by exact_mod_cast hn.2.2.1
    exact ⟨xpos hm hs2,optimizer_quadratic hm hs1 hs2
      (by exact_mod_cast hT.2.1) (by exact_mod_cast hT.2.2) hn.1 (hn.2.2.2 _ hT.2.1 hT.2.2)⟩
  have lim := squeeze_optimizer hp Bl al dom
  have out := lim.sub (z_over_m top)
  simp only [sub_zero] at out
  apply out.congr
  intro n; dsimp [X,j,z,L]; ring

end HeavyMono.First
