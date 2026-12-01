import HeavyRecurrence

noncomputable section
open Real Set Broom
namespace WeightedBroom.Structure

def rate (x : ℝ) := log x-log (x-1)

theorem deriv_g {x : ℝ} (hx : 1<x) : HasDerivAt g (rate x) x := by
  have p : 0<x := by linarith
  have q : 0<x-1 := by linarith
  have d : HasDerivAt (fun y : ℝ => h (y-1)) ((log (x-1)+1)*1) x := by
    simpa [h,Function.comp_def] using (Real.hasDerivAt_mul_log q.ne').comp x ((hasDerivAt_id x).sub_const 1)
  convert (Real.hasDerivAt_mul_log p.ne').sub d using 1; dsimp [rate]; ring

theorem rate_pos {x : ℝ} (hx : 1<x) : 0<rate x :=
  sub_pos.mpr (log_lt_log (by linarith) (by linarith))

theorem rate_anti {x y : ℝ} (hx : 1<x) (hxy : x≤y) : rate y≤rate x := by
  have xp : 0<x := by linarith
  have yp : 0<y := by linarith
  have xp' : 0<x-1 := by linarith
  have yp' : 0<y-1 := by linarith
  unfold rate
  rw [← log_div yp.ne' yp'.ne',← log_div xp.ne' xp'.ne']
  exact log_le_log (div_pos yp yp') ((div_le_div_iff₀ yp' xp').mpr (by nlinarith))

theorem tangent {x y : ℝ} (hx : 1<x) (hxy : x≤y) : g y-g x ≤ (y-x)*rate x := by
  let f := fun z : ℝ => z*rate x-g z
  have D (z : ℝ) (hz : x≤z) : HasDerivAt f (1*rate x-rate z) z :=
    ((hasDerivAt_id z).mul_const _).sub (deriv_g (hx.trans_le hz))
  have mono : MonotoneOn f (Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun z hz => (D z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (D z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hh : x≤z := interior_subset hz
      rw [(D z hh).deriv]
      linarith [rate_anti hx hh]
  have H := mono (left_mem_Ici : x∈Ici x) hxy hxy
  dsimp [f] at H; linarith

theorem base_one (r : ℝ) {n : ℕ} (hn : 2≤n) : star 1 r n=Broom.starValue r n := by
  have hp : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  have z : M 1 n=(n:ℝ) := by dsimp [M]; ring
  simp [star,Broom.starValue,z,h,hp.ne',mul_sub,mul_comm]

theorem step_one (r : ℝ) {n : ℕ} (hn : 1≤n) : step 1 r n=Broom.step r n := by
  have z : M 1 n=(n:ℝ) := by dsimp [M]; ring
  simp [step,Broom.step,g,h,Broom.h,z,Nat.cast_sub hn]

theorem value_one (r : ℝ) (n : ℕ) : V 1 r n=Broom.value r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change min (star 1 r (n+2)) (V 1 r (n+1)+step 1 r (n+2)) = _
      rw [base_one r (by omega),step_one r (by omega),ih]
      rfl

/-- If a binary peel is no more expensive than a star, and the best ordinary
subtree at its predecessor is itself a star, the slope comparison is strict
at each size at least three. -/
theorem peel_of_star {r : ℝ} {n : ℕ} (hn : 3≤n)
    (hle : Broom.starValue r (n-1) + step 1 r n ≤ Broom.starValue r n) :
    rate n < r*log 2 := by
  have hn3 : (3:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<log 2 := log_pos (by norm_num)
  have z : M 1 n=(n:ℝ) := by dsimp [M]; ring
  simp only [Broom.starValue,step,z,Nat.cast_sub (show 1≤n by omega),Nat.cast_one] at hle
  have low : g n/log 2 ≤ 1+((n:ℝ)-1)*r := by linarith
  have u := (div_le_iff₀ hp).mp low
  have identity : g n-((n:ℝ)-1)*rate n=log n := by dsimp [g,rate,h]; ring
  have hi : log 2<log (n:ℝ) := log_lt_log (by norm_num) (by linarith)
  by_contra! hh
  have := mul_le_mul_of_nonneg_left hh (show 0≤(n:ℝ)-1 by linarith)
  nlinarith

theorem rate_if_not_star {r : ℝ} (n : ℕ) (hn : 2≤n)
    (hs : V 1 r n < star 1 r n) : rate n < r*log 2 := by
  induction n, hn using Nat.le_induction with
  | base => rw [V_two] at hs; exact False.elim (lt_irrefl _ hs)
  | succ n hn ih =>
    have hstar : V 1 r n ≤ star 1 r n := (V_rec 1 r hn).le.trans (min_le_left _ _)
    rcases hstar.eq_or_lt with eq | lt
    · have rec := V_rec 1 r (show 2≤n+1 by omega)
      simp only [Nat.add_sub_cancel] at rec
      have hle : V 1 r n + step 1 r (n+1) < star 1 r (n+1) := by
        rw [rec,min_lt_iff] at hs; exact hs.resolve_left (lt_irrefl _)
      rw [eq,base_one r hn,base_one r (by omega)] at hle
      apply peel_of_star (by omega)
      simpa only [Nat.add_sub_cancel] using hle.le
    · exact (rate_anti (by exact_mod_cast (show 1<n by omega))
        (show (n:ℝ)≤((n+1:ℕ):ℝ) by push_cast; linarith)).trans_lt (ih lt)

/-- Root where the heavy child is a single leaf, and one other child has k
ordinary leaves. All other children are ordinary singletons. -/
def wrong (w r : ℝ) (d k : ℕ) : ℝ :=
  V 1 r k + (h (w+k+d-2)-h w-h k)/log d-r*(w+k+d-2)

theorem arity_log_bound (d : ℕ) (hd : 2≤d) : log (d:ℝ) ≤ ((d:ℝ)-1)*log 2 := by
  rcases hd.eq_or_lt with he | he
  · subst d; norm_num
  · have h := WeightedBroom.Heavy.mul_log_two_gt (d-1) (by omega)
    simpa [Nat.cast_sub (show 1≤d by omega)] using h.le

/-- Rotating a binary handle above the old root gives a strictly cheaper
linear functional when the heavy root leaf has weight greater than one. -/
theorem rotate_strict {w r : ℝ} (hw : 1<w) {d k : ℕ} (hd : 2≤d) (hk : 3≤k)
    (hstep : V 1 r k = V 1 r (k-1)+step 1 r k)
    (hr : rate k<r*log 2) :
    wrong w r d (k-1)+step w r (d+k-1) < wrong w r d k := by
  let X := w+k+d-2
  have dl : (2:ℝ)≤d := by exact_mod_cast hd
  have kl : (3:ℝ)≤k := by exact_mod_cast hk
  have Xg : (k:ℝ)+1 < X := by dsimp [X]; linarith
  have Xd : (d:ℝ)-1 ≤ X-k := by dsimp [X]; linarith
  have c : 0<log 2 := log_pos (by norm_num)
  have ld : log 2≤log (d:ℝ) := log_le_log (by norm_num) dl
  have ld0 := c.trans_le ld
  have inv : 0≤1/log 2-1/log (d:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le c ld)
  have ar := arity_log_bound d hd
  have A : log d ≤ (X-k)*log 2 := ar.trans (mul_le_mul_of_nonneg_right Xd c.le)
  have algebra : (X-k)*(1/log 2-1/log d) ≤ (X-k-1)/log 2 := by
    apply (mul_le_mul_right (mul_pos c ld0)).mp
    calc
      _ = (X-k)*(log d-log 2) := by field_simp
      _ ≤ (X-k-1)*log d := by nlinarith only [A]
      _ = _ := by field_simp; ring
  have k1 : (1:ℝ)<k := by linarith
  have tan := tangent k1 (show (k:ℝ)≤X by linarith)
  have R := mul_le_mul_of_nonneg_right tan inv
  have P := mul_le_mul_of_nonneg_left algebra (rate_pos k1).le
  have Rr : rate k/log 2 < r := (div_lt_iff₀ c).mpr hr
  have Q := mul_lt_mul_of_pos_right Rr (show 0<X-k-1 by linarith)
  have claim : (g X-g k)*(1/log 2-1/log d) < r*(X-k-1) := by
    simp only [div_eq_mul_inv,one_mul] at *
    nlinarith only [R,P,Q]
  have I : M w (d+k-1)=X := by
    simp [M,X,Nat.cast_sub (show 1≤d+k by omega)]; ring
  have I' : M 1 k=(k:ℝ) := by dsimp [M]; ring
  unfold wrong; rw [hstep,step,step,I,I']
  have js : w+(↑(k-1:ℕ):ℝ)+d-2=X-1 := by
    rw [Nat.cast_sub (by omega : 1≤k)]; dsimp [X]; push_cast; ring
  rw [js]; rw [Nat.cast_sub (by omega : 1≤k)]
  change _ < _+ (h X-h w-h k)/log d-r*X
  dsimp [g] at claim ⊢
  simp only [div_eq_mul_inv,one_mul,Nat.cast_one] at *
  nlinarith only [claim]

end WeightedBroom.Structure
