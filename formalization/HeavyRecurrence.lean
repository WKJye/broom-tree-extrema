import HeavyModel
import Broom.Optimization
import JumpCurvature

noncomputable section
open Real Set Broom
namespace WeightedBroom
namespace Structure

def M (w : ℝ) (n : ℕ) := w+n-1
def g (x : ℝ) := h x - h (x-1)
def star (w r : ℝ) (n : ℕ) := (h (M w n)-h w)/log n - r*M w n
def step (w r : ℝ) (n : ℕ) := g (M w n)/log 2 - r*M w n
def V (w r : ℝ) : ℕ → ℝ
  | 0 | 1 => 0
  | n+2 => min (star w r (n+2)) (V w r (n+1)+step w r (n+2))

theorem V_rec (w r : ℝ) {n : ℕ} (hn : 2≤n) :
    V w r n = min (star w r n) (V w r (n-1)+step w r n) := by
  obtain ⟨n,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  rfl

theorem V_two (w r : ℝ) : V w r 2=star w r 2 := by
  have E : step w r 2 = star w r 2 := by
    simp [star,step,g,M]; ring_nf
  rw [V_rec _ _ (by decide), E]
  simp [V]

theorem step_midpoint {w : ℝ} (hw : 1≤w) (r : ℝ) {n : ℕ} (hn : 2≤n) :
    step w r n+step w r (n+2) ≤ 2*step w r (n+1) := by
  let x := M w n
  have hr : (2:ℝ)≤n := by exact_mod_cast hn
  have hp : 1<x := by dsimp [x,M]; linarith
  have H := Broom.strictConcave_entropyDiff.slope_anti_adjacent
    (x:=x) (y:=x+1) (z:=x+2) hp (show 1<x+2 by linarith) (by linarith) (by linarith)
  have H' : (g (x+2)-g (x+1)) ≤ (g (x+1)-g x) := by
    convert H.le using 1 <;> dsimp [g,h] <;> ring_nf
  have e1 : M w (n+1)=x+1 := by simp [x,M]; ring
  have e2 : M w (n+2)=x+2 := by simp [x,M]; ring
  unfold step; rw [e1,e2]; change g x / _ - r*x + _ ≤ _
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have uu := div_le_div_of_nonneg_right H' hl.le
  simp only [sub_div] at uu
  linarith

theorem discr_concave_of_base {w r : ℝ} (hw : 1≤w)
    (base : V w r 1+V w r 3 ≤ 2*V w r 2)
    (stars : ∀ n : ℕ, 2≤n → star w r n+star w r (n+2) ≤ 2*star w r (n+1))
    (n : ℕ) (hn : 1≤n) : V w r n+V w r (n+2) ≤ 2*V w r (n+1) := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    have hl : 2≤n+1 := by omega
    have hm : 2≤n+1+1 := by omega
    have hu : 2≤n+1+2 := by omega
    by_cases H : star w r (n+1+1) ≤ V w r (n+1) + step w r (n+1+1)
    · rw [V_rec _ _ hm, Nat.add_sub_cancel, min_eq_left H]
      have L := (V_rec w r hl).le.trans (min_le_left _ _)
      have U := (V_rec w r hu).le.trans (min_le_left _ _)
      linarith [stars (n+1) hl]
    · rw [V_rec _ _ hm, Nat.add_sub_cancel, min_eq_right (le_of_not_ge H)]
      have L := (V_rec w r hl).le.trans (min_le_right _ _)
      have U := (V_rec w r hu).le.trans (min_le_right _ _)
      have S := step_midpoint hw r hl
      simp only [Nat.add_sub_cancel] at *
      have index : n+1+2-1=n+2 := by omega
      rw [index] at U
      linarith

theorem star_midpoint {w : ℝ} (hw : 1≤w) (r : ℝ) {n : ℕ} (hn : 2≤n) :
    star w r n+star w r (n+2) ≤ 2*star w r (n+1) := by
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have H := HeavyJumpCurve.normalized_second_nonpos hw hn'
  simp only [HeavyJumpCurve.delta,HeavyJumpCurve.X] at H
  have h1 : (n:ℝ)+1+1=n+2 := by ring
  rw [h1] at H
  unfold star M h; push_cast
  convert (show ((n+(w-1))*log (n+(w-1))-w*log w)/log n - r*(n+(w-1)) +
      (((n:ℝ)+2+(w-1))*log (n+2+(w-1))-w*log w)/log (n+2) - r*(n+2+(w-1)) ≤
      2*((((n:ℝ)+1+(w-1))*log (n+1+(w-1))-w*log w)/log (n+1) - r*(n+1+(w-1)))
      by linarith only [H]) using 1 <;> ring_nf

def Child (w r : ℝ) (d n : ℕ) := V w r n-h (M w n)/log d

theorem child_mid (w r : ℝ) (hw : 1≤w) {d n : ℕ} (hd : 2≤d) (hn : 1≤n)
    (vcon : ∀ j : ℕ, 1≤j → V w r j+V w r (j+2)≤2*V w r (j+1)) :
    Child w r d n+Child w r d (n+2) < 2*Child w r d (n+1) := by
  let x := M w n
  have hnr : (1:ℝ)≤n := by exact_mod_cast hn
  have hx : 0≤x := by dsimp [x,M]; linarith
  have H := Real.strictConvexOn_mul_log.slope_strict_mono_adjacent
    (x:=x) (y:=x+1) (z:=x+2) hx (show 0≤x+2 by linarith) (by linarith) (by linarith)
  have E : 2*h (x+1) < h x+h (x+2) := by
    simp only [show x+2-(x+1)=1 by ring, show x+1-x=1 by ring, div_one] at H
    unfold h; linarith
  have ld : 0<log (d:ℝ) := log_pos (by exact_mod_cast (show 1<d by omega))
  have e1 : M w (n+1)=x+1 := by simp [x,M]; ring
  have e2 : M w (n+2)=x+2 := by simp [x,M]; ring
  have s := div_lt_div_of_pos_right E ld
  rw [mul_div_assoc,add_div] at s
  unfold Child
  rw [e1,e2]
  linarith [vcon n hn]

def Cost (w r : ℝ) (n d : ℕ) :=
  V w r (n-d+1)+(h (M w n)-h (M w n-d+1))/log d-r*M w n

theorem depth_choice (w r : ℝ) (hw : 1≤w) {n : ℕ} (hn : 2≤n)
    (vcon : ∀ j : ℕ, 1≤j → V w r j+V w r (j+2)≤2*V w r (j+1))
    {d : ℕ} (hd : 2≤d) (hdn : d≤n) :
    V w r n ≤ Cost w r n d ∧ (Cost w r n d ≤ V w r n → d=2 ∨ d=n) := by
  have mids (j : ℕ) (hj : 2<j) (hjn : j<n) :
      Cost w r n (j-1)+Cost w r n (j+1)<2*Cost w r n j := by
    have hlo : (2:ℝ)≤j-1 := by rw [le_sub_iff_add_le]; exact_mod_cast (show 2+1≤j by omega)
    have hhi : (j:ℝ)+1≤M w n := by
      have x : (j:ℝ)+1≤n := by exact_mod_cast (show j+1≤n by omega)
      unfold M; linarith
    have R := Broom.rootTerm_midpoint hlo hhi
    let q := n-(j+1)+1
    have hq : 1≤q := by dsimp [q]; omega
    have ind := vcon q hq
    have r1 : n-(j-1)+1=q+2 := by dsimp [q]; omega
    have r2 : n-j+1=q+1 := by dsimp [q]; omega
    unfold Cost; rw [r1,r2]
    simp only [Nat.cast_sub (show 1≤j by omega),Nat.cast_one,Nat.cast_add] at *
    change _ + (V w r q + _ - _) < _
    unfold h; linarith
  have v := Broom.min_endpoints (Cost w r n) hn mids hd hdn
  have light : Cost w r n 2=V w r (n-1)+step w r n := by
    simp [Cost,step,g,show n-2+1=n-1 by omega]
    ring_nf
  have st : Cost w r n n=star w r n := by
    simp [Cost,star,V,M]
    ring_nf
  rw [light,st,min_comm,← V_rec w r hn] at v
  exact v

end Structure
end WeightedBroom
