import RootMoves
import WeightedBase

noncomputable section
open Set Real
namespace WeightedBroom.Structure

def bonus (w a : ℝ) := h (w+a-1)-h w-h a

private theorem bonus_der {w a : ℝ} (hw : 1≤w) (ha : 2≤a) :
    HasDerivAt (fun x => bonus x a) (log (w+a-1)-log w) w := by
  have hp : 0<w := by linarith
  have hh : 0<w+a-1 := by linarith
  have D := ((Real.hasDerivAt_mul_log hh.ne').comp w
    (((hasDerivAt_id w).add_const a).sub_const 1))
  convert (D.sub (Real.hasDerivAt_mul_log hp.ne')).sub_const (h a) using 1
  ring

theorem bonus_bounds {w a : ℝ} (hw : 1≤w) (ha : 2≤a) :
    0≤bonus w a ∧ bonus w a≤(w-1)*log a := by
  have zero : bonus 1 a=0 := by simp [bonus,h]
  have up : MonotoneOn (fun q=> bonus q a) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun q hq => (bonus_der hq ha).continuousAt.continuousWithinAt
    · exact fun q hq => (bonus_der (interior_subset hq) ha).differentiableAt.differentiableWithinAt
    · intro q hq
      have hp : 1≤q := interior_subset hq
      rw [(bonus_der hp ha).deriv]
      exact sub_nonneg.mpr (log_le_log (by linarith) (by linarith))
  let f := fun q => (q-1)*log a-bonus q a
  have D (q : ℝ) (hq : 1≤q) : HasDerivAt f (1*log a-(log (q+a-1)-log q)) q :=
    (((hasDerivAt_id q).sub_const 1).mul_const _).sub (bonus_der hq ha)
  have u2 : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun q hq => (D q hq).continuousAt.continuousWithinAt
    · exact fun q hq => (D q (interior_subset hq)).differentiableAt.differentiableWithinAt
    · intro q hq
      have hp : 1≤q := interior_subset hq
      rw [(D q hp).deriv]
      have hcmp : q+a-1≤q*a := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0≤a-1 by linarith)]
      have H := log_le_log (show 0<q+a-1 by linarith) hcmp
      rw [log_mul (by linarith) (by linarith)] at H
      linarith
  have s := up (left_mem_Ici : (1:ℝ)∈Ici 1) hw hw
  have v := u2 (left_mem_Ici : (1:ℝ)∈Ici 1) hw hw
  change bonus 1 a ≤ bonus w a at s
  dsimp [f] at v; rw [zero] at s v; exact ⟨s,by linarith⟩

theorem prefer_star_or_deeper {w r : ℝ} (hw : 1<w) (hr : 0<r) {d k : ℕ}
    (hd : 2≤d) (hk : 2≤k) (hs : V 1 r k = star 1 r k) :
    V w r (d+k-1) < wrong w r d k := by
  let n := d+k-1
  let X := w+k+d-2
  let Y := w+k-1
  have hn : 2≤n := by dsimp [n]; omega
  have nd : d<n := by dsimp [n]; omega
  have kd : n-d+1=k := by dsimp [n]; omega
  have cn : (n:ℝ)=(d:ℝ)+k-1 := by dsimp [n]; simp [Nat.cast_sub (show 1≤d+k by omega)]
  have cp : M w n=X := by rw [M,cn]; dsimp [X]; ring
  have cy : X-d+1=Y := by dsimp [X,Y]; ring
  have L := depth_choice w r hw.le hn (fun _ hj => value_midpoint hw.le r hj) hd nd.le
  have sv := (V_rec w r hk).le.trans (min_le_left _ _)
  have starn := (V_rec w r hn).le.trans (min_le_left _ _)
  have alt : V w r n ≤ star w r k + (h X - h Y)/log d-r*X := by
    have A := L.1
    rw [Cost,kd,cp,cy] at A
    linarith only [A,sv]
  have kdpos : (2:ℝ)≤k := by exact_mod_cast hk
  have ld : 0<log (d:ℝ) := log_pos (by exact_mod_cast (show 1<d by omega))
  have lk : 0<log (k:ℝ) := log_pos (by linarith)
  have ln' : log (d:ℝ)<log (n:ℝ) := log_lt_log (by positivity) (by exact_mod_cast nd)
  have hh := bonus_bounds hw.le kdpos
  let Z := bonus w k
  have dz : h Y-h w-h k=Z := rfl
  have dnn : (0:ℝ)≤Z := hh.1
  have dmax : Z≤(w-1)*log k := hh.2
  have wrongE : wrong w r d k = k*(1-r)+(h X-h w-h k)/log d-r*X := by
    rw [wrong,hs,base_one r hk,Broom.starValue]
  have id : wrong w r d k - (star w r k+(h X-h Y)/log d-r*X) =
      r*(w-1)-(1/log k-1/log d)*Z := by
    rw [wrongE,star]
    change _ - (((h Y-h w)/log k-r*Y)+_ - _) = _
    dsimp [Z,bonus,Y,h]
    field_simp; ring
  change V w r n < _
  by_cases hcmp : r ≤ 1-log k/log d
  · apply starn.trans_lt
    rw [star,cp,wrongE]
    have diff : 0<1/log (d:ℝ)-1/log (n:ℝ) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt ld ln')
    have tot : 0<h X-h w := by
      have wp : 0<w := by linarith
      have g' : w<X := by
        have dd : (2:ℝ)≤d := by exact_mod_cast hd
        dsimp [X]; linarith
      have ya : 0<log X := log_pos (by linarith)
      exact sub_pos.mpr (lt_of_lt_of_le (mul_lt_mul_of_pos_left (log_lt_log wp g') wp)
        (mul_le_mul_of_nonneg_right g'.le ya.le))
    have a := mul_pos diff tot
    have b := mul_nonneg (show (0:ℝ)≤k by positivity) (sub_nonneg.mpr hcmp)
    simp only [div_eq_mul_inv,one_mul] at *
    change _ < _+(_- _ - (k:ℝ)*log k)*_ - _
    nlinarith only [a,b]
  · apply alt.trans_lt
    apply sub_pos.mp; rw [id]
    have hp : 0<w-1 := sub_pos.mpr hw
    by_cases sign : 0≤1/log k-1/log d
    · have a := mul_le_mul_of_nonneg_left dmax sign
      have b := mul_lt_mul_of_pos_right (lt_of_not_ge hcmp) hp
      have v : (1/log k-1/log d)*((w-1)*log k)=(1-log k/log d)*(w-1) := by
        field_simp; ring
      rw [v] at a
      linarith
    · have a := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge sign) dnn
      linarith [mul_pos hr hp]

theorem wrong_bound {w r : ℝ} (hw : 1<w) (hr : 0<r) {d : ℕ} (hd : 2≤d)
    (k : ℕ) (hk : 1≤k) :
    V w r (d+k-1) ≤ wrong w r d k ∧
      (2≤k → V w r (d+k-1)<wrong w r d k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hs := (V_rec w r hd).le.trans (min_le_left _ _)
    have eq : wrong w r d 1=star w r d := by simp [wrong,star,V,h,M]; ring_nf
    simp only [Nat.add_sub_cancel,eq]
    exact ⟨hs, by omega⟩
  | succ k hk ih =>
    have h2 : 2≤k+1 := by omega
    have H : V 1 r (k+1) ≤ star 1 r (k+1) := (V_rec 1 r h2).le.trans (min_le_left _ _)
    suffices win : V w r (d+(k+1)-1)<wrong w r d (k+1) from ⟨win.le,fun _ => win⟩
    rcases H.eq_or_lt with eq | lt
    · exact prefer_star_or_deeper hw hr hd h2 eq
    · have h3 : 3≤k+1 := by
        by_contra! hh; have e : k+1=2 := by omega
        rw [e,V_two] at lt; exact lt_irrefl _ lt
      have rec := V_rec 1 r h2
      have hs : V 1 r (k+1)=V 1 r (k+1-1)+step 1 r (k+1) := by
        rw [rec,min_eq_right]
        rw [rec,min_lt_iff] at lt
        exact (lt.resolve_left (lt_irrefl _)).le
      have rot := rotate_strict hw hd h3 hs (rate_if_not_star (k+1) h2 lt)
      have vh := (V_rec w r (show 2≤d+(k+1)-1 by omega)).le.trans (min_le_right _ _)
      have e : d+(k+1)-1-1=d+k-1 := by omega
      rw [e] at vh
      rw [Nat.add_sub_cancel] at rot
      exact (vh.trans (add_le_add_right ih.1 _)).trans_lt rot

end WeightedBroom.Structure
