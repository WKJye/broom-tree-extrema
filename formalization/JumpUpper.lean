import JumpSizeBounds
import Mathlib.Data.Complex.ExponentialBounds

open Real Set Filter
noncomputable section
namespace HeavyJump
set_option maxHeartbeats 1000000

/-- Explicit finite-n bound for the true last transition. -/
theorem finite_last_three {m : ℕ} (hm : 4 ≤ m) : last m < 3*((m:ℝ)+1)*(1+log ((m:ℝ)+1)) := by
  obtain ⟨hw,_,s,hs,hb⟩ := last_spec hm
  have d := relaxed hm hs hb
  have sp : (2:ℝ)≤s := by exact_mod_cast hs
  have sm : (s:ℝ)≤m := by exact_mod_cast hb.2.1
  have np : 0<(m:ℝ)+1 := by positivity
  have l : log (1+(s:ℝ)) ≤ log ((m:ℝ)+1) := log_le_log (by linarith) (by linarith)
  by_cases eq : s=2
  · subst s
    norm_num1 at d l
    have v := mul_lt_mul_of_pos_right margin (show 0<2*last m by linarith)
    have l3 := log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))
    have br : 4*log 3<3*(1+log ((m:ℝ)+1)) := by linarith
    linarith only [d,v,mul_lt_mul_of_pos_left br np]
  · have s3 : (3:ℝ)≤s := by exact_mod_cast (show 3≤s by omega)
    have q := log_per_leaf_anti (show 1≤(3:ℝ) by norm_num) (show 1≤(s:ℝ) by linarith) s3
    change log (1+(s:ℝ))/(s:ℝ)≤log (1+3)/3 at q
    rw [show (1:ℝ)+3=2^2 by norm_num,log_pow] at q
    have mar : 1/6 < log 2-log (1+(s:ℝ))/(s:ℝ) := by linarith only [log_two_gt_d9,q]
    have v := mul_lt_mul_of_pos_right mar (show 0<2*last m by linarith)
    linarith only [d,v,mul_le_mul_of_nonneg_left l np.le,np]

private def kernel (s : ℝ) := 2*log 2*s-(log (1+s))^2-(2-log 2)*log (1+s)

private lemma kernel_positive {s : ℝ} (hs : 2 ≤ s) : 0 < kernel s := by
  have l3 : log 3 < 111/100 := by
    have h := HeavyMono.ell_upper (u:=8) (v:=9) (by norm_num) (by norm_num)
    rw [show (8:ℝ)=2^3 by norm_num,show (9:ℝ)=3^2 by norm_num,log_pow,log_pow] at h
    norm_num1 at h
    linarith only [h,log_two_lt_d9]
  have l2 : 69/100 < log 2 := by linarith only [log_two_gt_d9]
  have z3 : 0 < log 3 := log_pos (by norm_num)
  have mon : MonotoneOn kernel (Ici 2) := by
    have deriv (x : ℝ) (hx : 2≤x) : HasDerivAt kernel
      (2*log 2 - (2*log (1+x)+2-log 2)/(1+x)) x := by
      have z := ((hasDerivAt_id x).const_add 1).log (show 1+x ≠ 0 by linarith)
      have d := (((hasDerivAt_id x).const_mul (2*log 2)).sub (z.pow 2)).sub (z.const_mul (2-log 2))
      convert d using 1
      dsimp; ring
    apply monotoneOn_of_deriv_nonneg (convex_Ici (2:ℝ))
    · intro x hx; exact (deriv _ hx).continuousAt.continuousWithinAt
    · intro x hx; exact (deriv _ (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx2 : 2≤x := interior_subset hx
      rw [(deriv x hx2).deriv]
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (show 0<1+x by linarith)).mpr
      have t := HeavyMono.ell_upper (u:=3) (v:=1+x) (by norm_num) (by linarith)
      nlinarith only [t,l2,l3,mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr l2.le)]
  have base : 0<kernel 2 := by
    dsimp [kernel]; norm_num1
    have sq := mul_lt_mul_of_pos_right l3 z3
    nlinarith only [sq,l3,l2,mul_lt_mul_of_pos_right l2 z3]
  exact base.trans_le (mon (by simp) hs hs)

/-- The true ratio comparison needs only the entropy deficit of each possible broom head. -/
private lemma deficit {s w L : ℝ} (hs : 2≤s) (hw : 1≤w)
    (hL : 1+log (w+s)≤L) (hbig : log (1+s)+2 ≤ L) :
    F s w ≤ (s-1)*(L-log 2) := by
  let z := log (1+s)
  let c := log 2
  have zp : 0<z := log_pos (by linarith)
  have cz : c≤z := log_le_log (by norm_num) (by linarith)
  have pos : 0<c := log_pos (by norm_num)
  have sp : 0<s := by linarith
  have maxc : 0<c*s-z := by
    have p := log_per_leaf_anti (show 1≤(2:ℝ) by norm_num) (show 1≤s by linarith) hs
    change z/s≤log (1+2)/2 at p; norm_num1 at p
    have := (div_lt_iff₀ sp).mp (show z/s<c by dsimp [c];linarith only [p,margin]); linarith
  have hb : E s w ≤ L := (entropy_average_bounds (by linarith) hw).2.trans hL
  have hb2 := (div_le_iff₀ sp).mp hb
  have a : 0≤1-c/z := sub_nonneg.mpr ((div_le_one zp).mpr cz)
  change (1-c/z)*H s w ≤ (s-1)*(L-c)
  apply (mul_le_mul_of_nonneg_left hb2 a).trans
  apply (mul_le_mul_right zp).mp
  have ka := kernel_positive hs
  change 0 < 2*c*s-z^2-(2-c)*z at ka
  change z+2≤L at hbig
  have main := mul_le_mul_of_nonneg_right hbig maxc.le
  have eq : (1-c/z)*(L*s)*z=(z-c)*(L*s) := by field_simp [zp.ne'] <;> ring
  rw [eq]
  nlinarith only [ka,main]

def finiteCriterion (m : ℕ) (w : ℝ) :=
  log (1+(m:ℝ)/w)+(((m:ℝ)+1)+2)*(1+log w)/(2*w+((m:ℝ)+1))

/-- At and beyond any weight satisfying the stated criterion every longer head loses. -/
theorem finite_criterion_sufficient {m s : ℕ} {w v : ℝ} (hs : 2≤s) (hsm : s≤m)
    (hw : exp 1*((m:ℝ)+1)≤w) (crit : finiteCriterion m w<log 2) (hv : w≤v) :
    broomScore m 1 v<broomScore m s v := by
  have sx : (2:ℝ)≤s := by exact_mod_cast hs
  have sm : (s:ℝ)≤m := by exact_mod_cast hsm
  let n := (m:ℝ)+1
  let L := 1+log (w+(m:ℝ))
  have np : 0<n := by dsimp [n];positivity
  have wge : n ≤ w := (le_mul_of_one_le_left np.le (one_le_exp (by norm_num))).trans hw
  have wp : 1≤w := by dsimp [n] at wge;linarith
  have pos : 0<w := by linarith
  have sp : 0<(s:ℝ) := by linarith
  have mp : 0<(m:ℝ) := by linarith
  have ln : log n+1≤log w := by
    have o := log_le_log (mul_pos (exp_pos 1) np) hw
    rw [log_mul (exp_pos _).ne' np.ne',log_exp] at o
    linarith only [o]
  have Fbound : F s w ≤ ((s:ℝ)-1)*(L-log 2) := by
    apply deficit sx wp
    · exact add_le_add_left (log_le_log (show 0<w+(s:ℝ) by linarith) (show w+(s:ℝ)≤w+(m:ℝ) by linarith)) 1
    · have a : log (1+(s:ℝ))≤log n := log_le_log (by linarith) (by dsimp [n];linarith)
      have b : log w≤log (w+(m:ℝ)) := log_le_log pos (by linarith)
      dsimp [L];linarith only [a,b,ln]
  let g := 1+log w
  have d : 0<w+n/2 := by linarith
  have cform : C n w=E m w/(w+n/2) := by
    change H (n-1) w/((n-1)*(w+n/2))=H m w/(m:ℝ)/(w+n/2)
    rw [show n-1=(m:ℝ) by dsimp [n]; ring,div_div]
  have x : 0<1+(m:ℝ)/w := by positivity
  have lc : log (w+(m:ℝ))=log w+log (1+(m:ℝ)/w) := by
    rw [←log_mul pos.ne' x.ne']; congr 1; field_simp [pos.ne']
  have id : L-(w-1)*(g/(w+n/2))=finiteCriterion m w := by
    dsimp [L,finiteCriterion,g];rw [lc]
    change _=log (1+(m:ℝ)/w)+(n+2)*(1+log w)/(2*w+n)
    have eq : 2*w+n=2*(w+n/2) := by ring
    rw [eq];field_simp [d.ne'] <;> ring
  have cg : g/(w+n/2)≤C n w := by
    rw [cform]
    exact div_le_div_of_nonneg_right (entropy_average_bounds (s:=(m:ℝ)) (by linarith) wp).1 d.le
  have cp : 0<C n w := by
    have p : 0<g/(w+n/2) := div_pos (by dsimp [g];linarith [log_nonneg wp]) d
    exact p.trans_le cg
  have k : L-log 2 < (w+(s:ℝ)/2)*C n w := by
    have ia := mul_le_mul_of_nonneg_left cg (sub_nonneg.mpr wp)
    have ib := mul_lt_mul_of_pos_right (show w-1<w+(s:ℝ)/2 by linarith) cp
    linarith only [id,crit,ia,ib]
  have dd : 0<((s:ℝ)-1)*(w+(s:ℝ)/2) := mul_pos (by linarith) (by linarith)
  have now : broomScore m 1 w<broomScore m s w := by
    apply (competition wp hs hsm).1.mpr
    apply (div_lt_iff₀ dd).mpr
    change F s w < C n w * _
    have z := mul_lt_mul_of_pos_left k (show 0<(s:ℝ)-1 by linarith)
    exact (Fbound.trans_lt z).trans_eq (by ring)
  rcases lt_or_eq_of_le hv with h|rfl
  · exact HeavyMono.pair_crossing (by norm_num) (by exact_mod_cast hs) (by exact_mod_cast hsm) wp h now.le
  · exact now

end HeavyJump
