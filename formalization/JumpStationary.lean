import JumpHeadScale

noncomputable section
namespace HeavyJump
open Real Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

def slopeLog (w x : ℝ) := HeavyMono.aa x / HeavyMono.a x +
  (1+log (w+x))/H x w - 1/(x-1) - 1/(2*w+x)
private def fLog (w x : ℝ) := log (HeavyMono.a x)+log (H x w)-log (x-1)-log (w+x/2)

private lemma aPos {x : ℝ} (hx : 1<x) : 0<HeavyMono.a x := by
  apply sub_pos.mpr
  apply (div_lt_one (log_pos (by linarith : 1<1+x))).mpr
  exact log_lt_log (by norm_num) (by linarith)
private lemma f_deriv {w x : ℝ} (hw : 1≤w) (hx : 1<x) :
    HasDerivAt (fLog w) (slopeLog w x) x := by
  have p := (aPos hx).ne'
  have t := (HeavyMono.h_pos hw hx.le).ne'
  have h' := (HeavyMono.h_dx (show 0<w+x by linarith)).log t
  have a' := (HeavyMono.a_d hx.le).log p
  have x' := ((hasDerivAt_id x).sub_const 1).log (by linarith : x-1≠0)
  have y' := (((hasDerivAt_id x).div_const 2).const_add w).log (by linarith : w+x/2≠0)
  convert ((a'.add h').sub x').sub y' using 1
  dsimp [slopeLog,H,HeavyMono.h]
  congr 1
  field_simp <;> ring
private lemma f_eq {w x : ℝ} (hw : 1≤w) (hx : 1<x) : fLog w x = log (T x w) := by
  have p := (aPos hx).ne'
  have t : H x w ≠ 0 := (HeavyMono.h_pos hw hx.le).ne'
  have d : x-1 ≠ 0 := by linarith
  have d' : w+x/2 ≠ 0 := by linarith
  unfold T F
  change _= log ((HeavyMono.a x*H x w)/((x-1)*(w+x/2)))
  rw [log_div (mul_ne_zero p t) (mul_ne_zero d d'),log_mul p t, log_mul d d']
  dsimp [fLog]; ring

private lemma slope_cont {w x : ℝ} (hw : 1≤w) (hx : 1<x) : ContinuousAt (slopeLog w) x := by
  have ap := (aPos hx).ne'
  have hp : H x w ≠ 0 := (HeavyMono.h_pos hw hx.le).ne'
  have a := (HeavyMono.aa_d hx.le).continuousAt.div (HeavyMono.a_d hx.le).continuousAt ap
  have h : ContinuousAt (fun u => 1+log (w+u)) x := by fun_prop (disch := linarith)
  have b := h.div (HeavyMono.h_dx (show 0<w+x by linarith)).continuousAt hp
  have c : ContinuousAt (fun u : ℝ => 1/(u-1)) x := by fun_prop (disch := linarith)
  have d : ContinuousAt (fun u : ℝ => 1/(2*w+u)) x := by fun_prop (disch := linarith)
  exact ((a.add b).sub c).sub d

theorem stationary_neighbor {m s : ℕ} (hm : 4≤m) (s0 : 3≤s) (sm : s+1≤m)
    (hb : wins m s (last m)) :
    ∃ x : ℝ, (s:ℝ)-1 < x ∧ x < (s:ℝ)+1 ∧ slopeLog (last m) x=0 := by
  let w := last m
  have sp : (3:ℝ)≤s := by exact_mod_cast s0
  obtain ⟨hw,hc,_⟩ := last_spec hm
  have opt (j : ℕ) (hj : 2≤j) (hjm : j≤m) : fLog w j ≤ fLog w s := by
    have hj' : (2:ℝ)≤j := by exact_mod_cast hj
    have tj := (competition hw hj hjm).2.mp (hc.2.2 j (by omega) hjm)
    rw [← terminal_eq_challenger hw hc (by omega) hb] at tj
    rw [f_eq hw (by linarith),f_eq hw (by linarith)]
    have p : 0<T j w := by
      unfold T F
      exact div_pos (mul_pos (aPos (by linarith)) (HeavyMono.h_pos hw (by linarith)))
        (mul_pos (by linarith) (by dsimp [w];linarith))
    exact log_le_log p tj
  have left := opt (s-1) (by omega) (by omega)
  have right := opt (s+1) (by omega) sm
  rw [Nat.cast_sub (by omega : 1≤s),Nat.cast_one] at left
  rw [Nat.cast_add,Nat.cast_one] at right
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope (fLog w) (slopeLog w)
    (show (s:ℝ)-1 < s by linarith)
    (fun x hx => (f_deriv hw (show 1<x by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => f_deriv hw (by linarith [hx.1]))
  obtain ⟨b,hb',eb⟩ := exists_hasDerivAt_eq_slope (fLog w) (slopeLog w)
    (show (s:ℝ)<s+1 by linarith)
    (fun x hx => (f_deriv hw (show 1<x by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => f_deriv hw (by linarith [hx.1]))
  rw [show (s:ℝ)-(s-1)=1 by ring,div_one] at ea
  rw [show (s:ℝ)+1-s=1 by ring,div_one] at eb
  have ab : a≤b := (ha.2.trans hb'.1).le
  have cont : ContinuousOn (slopeLog w) (Icc a b) := fun x hx =>
    (slope_cont hw (by linarith [hx.1,ha.1] : 1<x)).continuousWithinAt
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc' ab cont (show 0 ∈ Icc _ _ from
    ⟨by linarith only [right,eb],by linarith only [left,ea]⟩)
  exact ⟨x,ha.1.trans_le hx.1,hx.2.trans_lt hb'.2,hzero⟩

theorem entropy_derivative_bounds {w x : ℝ} (hw : 1≤w) (hx : 1≤x) :
    0 ≤ (1+log (w+x))/H x w-1/x ∧
    (1+log (w+x))/H x w-1/x ≤ 1/(w*(1+log w)) := by
  have h0 : 0<w := by linarith
  have xp : 0<x := by linarith
  have gp : 0<1+log w := by linarith [log_nonneg hw]
  have ep : 0<E x w := gp.trans_le (entropy_average_bounds hx hw).1
  have hp : 0<H x w := HeavyMono.h_pos hw hx
  obtain ⟨lo,hi⟩ := entropy_average_bounds hx hw
  have e := HeavyMono.ell_upper (u:=w) (v:=w+x) h0 (by linarith)
  rw [add_sub_cancel_left] at e
  have eq : (1+log (w+x))/H x w-1/x = (1+log (w+x)-E x w)/(x*E x w) := by
    unfold E; field_simp [hp.ne',xp.ne'] <;> ring_nf <;> simp
  rw [eq]
  refine ⟨div_nonneg (sub_nonneg.mpr hi) (mul_pos xp ep).le,?_⟩
  calc
    _ ≤ (x/w)/(x*E x w) := (div_le_div_iff_of_pos_right (mul_pos xp ep)).mpr (by linarith only [lo,e])
    _ = 1/(w*E x w) := by field_simp [xp.ne',h0.ne',ep.ne'] <;> ring
    _ ≤ _ := one_div_le_one_div_of_le (mul_pos h0 gp) (mul_le_mul_of_nonneg_left lo h0.le)

end HeavyJump
