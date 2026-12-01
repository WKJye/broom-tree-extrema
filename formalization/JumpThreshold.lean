import Jump
import JumpLeafOrder
import Crossing

namespace HeavyJump
open Set HeavyMono
noncomputable section
set_option autoImplicit false

private lemma a1 : a 1=0 := by
  have hc : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  norm_num [a,hc]
private lemma Frel (s w : ℝ) : F s w = qnum 1 s w := by
  simp only [qnum, f, a1, zero_mul, sub_zero]
  rfl
private lemma gap1 (s w : ℝ) : gap 1 s w = w+s/2 := by unfold gap; ring
private lemma Tpos {s w : ℝ} (hs : 2≤s) (hw : 1≤w) : 0<T s w := by
  unfold T; rw [Frel]
  apply div_pos (qnum_pos hw (by norm_num) (by linarith))
  apply mul_pos <;> linarith

private lemma Tlog {s w : ℝ} (hs : 2≤s) (hw : 1≤w) :
    Real.log (T s w) = Real.log (qnum 1 s w) - Real.log (s-1) - Real.log (gap 1 s w) := by
  have hq := qnum_pos (t:=1) (x:=s) hw (by norm_num) (by linarith)
  have hp : 0<s-1 := by linarith
  have hd : 0<w+s/2 := by linarith
  rw [T,Frel,Real.log_div hq.ne' (mul_pos hp hd).ne',Real.log_mul hp.ne' hd.ne',gap1]
  ring

private def L (s w : ℝ) := Real.log (qnum 1 s w)-Real.log (s-1)-Real.log (gap 1 s w)
private lemma Ld {s w : ℝ} (hs : 2≤s) (hw : 1≤w) :
    HasDerivAt (L s) (q 1 s w-1/(gap 1 s w)) w := by
  have qd := (qnum_deriv (t:=1) (x:=s) (show 0<w by linarith) (by linarith) (by linarith)).log
    (qnum_pos hw (by norm_num) (by linarith)).ne'
  have gd : HasDerivAt (gap 1 s) 1 w := (hasDerivAt_id w).add_const _
  have ld := gd.log (by rw [gap1]; linarith : gap 1 s w ≠ 0)
  exact (qd.sub_const (Real.log (s-1))).sub ld

theorem challenger_persistence {s t w v : ℝ} (ht : 2≤t) (hst : t<s)
    (hw : 1≤w) (hwv : w<v) (hT : T t w ≤ T s w) : T t v < T s v := by
  have hs : 2≤s := by linarith
  have hv := hw.trans hwv.le
  have d (x : ℝ) (hx : 1≤x) := (Ld hs hx).sub (Ld ht hx)
  have sm : StrictMonoOn (fun x => L s x-L t x) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (1:ℝ))
    · intro x hx; exact (d x hx).continuousAt.continuousWithinAt
    · intro x hx
      have h1 : 1≤x := interior_subset hx
      rw [(d x h1).deriv]
      linarith only [offset_strict (t:=1) h1 (by norm_num) (show 1+1≤t by linarith) hst]
  have hwlog : L t w ≤ L s w := by
    have e := Real.log_le_log (Tpos ht hw) hT
    rwa [Tlog ht hw,Tlog hs hw] at e
  apply (Real.log_lt_log_iff (Tpos ht hv) (Tpos hs hv)).mp
  rw [Tlog ht hv,Tlog hs hv]
  change L t v < L s v
  have e : L s w-L t w < L s v-L t v := sm hw hv hwv
  linarith

def broomScore (m s : ℕ) (w : ℝ) := HeavyMono.score m s w
def wins (m s : ℕ) (w : ℝ) := 1 ≤ s ∧ s ≤ m ∧ ∀ j, 1 ≤ j → j ≤ m → broomScore m s w ≤ broomScore m j w

private lemma Cscore {m : ℕ} {w : ℝ} : broomScore m 1 w = C ((m:ℝ)+1) w := by
  simp [broomScore,HeavyMono.score,numer,massDen,f,a1,C,H,h]

theorem competition {m s : ℕ} {w : ℝ} (hw : 1≤w) (hs : 2≤s) (hsm : s≤m) :
    (broomScore m 1 w < broomScore m s w ↔ T s w < C ((m:ℝ)+1) w) ∧
    (broomScore m 1 w ≤ broomScore m s w ↔ T s w ≤ C ((m:ℝ)+1) w) := by
  have hs' : (2:ℝ)≤s := by exact_mod_cast hs
  have hm' : (s:ℝ)≤m := by exact_mod_cast hsm
  let v := (s:ℝ)
  let b := (m:ℝ)*(w+((m:ℝ)+1)/2)
  let d := ((s:ℝ)-1)*(w+(s:ℝ)/2)
  have bp : 0<b := by dsimp [b]; apply mul_pos <;> linarith
  have dp : 0<d := by dsimp [d]; apply mul_pos <;> linarith
  have z : b-d = massDen (m:ℝ) s w := by unfold b d massDen; ring
  have bd : 0<b-d := by rw [z]; unfold massDen; apply mul_pos <;> linarith
  have c : C ((m:ℝ)+1) w = H m w/b := by simp [C,b]
  have bs : broomScore m s w = (H m w-F s w)/(b-d) := by rw [z]; rfl
  rw [Cscore,c,bs]
  change (H m w / b < (H m w-F s w)/(b-d) ↔ F s w/d < H m w/b) ∧
    (H m w / b ≤ (H m w-F s w)/(b-d) ↔ F s w/d ≤ H m w/b)
  simp only [div_lt_div_iff₀ bp bd,div_lt_div_iff₀ dp bp,
    div_le_div_iff₀ bp bd,div_le_div_iff₀ dp bp]
  constructor <;> constructor <;> intro e <;> linarith only [e]

private lemma d_positive {s : ℕ} {w : ℝ} (hs : 2≤s) (hw : 1≤w) :
    0 < ((s:ℝ)-1)*(w+(s:ℝ)/2) := by
  have hs' : (2:ℝ)≤s := by exact_mod_cast hs
  apply mul_pos <;> linarith

theorem challenger_dominance {w : ℝ} (hw : 1≤w) (hlt : T 3 w < T 2 w)
    {s : ℕ} (hs : 3≤s) : T s w < T 2 w := by
  let P := fun i : ℕ => F i w - T 2 w * (((i:ℝ)-1)*(w+(i:ℝ)/2))
  have c : HeavyJumpGeometry.ThirdNegative P := by
    intro i hi
    have v := numerator_third_negative hw i hi
    change _ < 0 at v
    convert v using 1
    simp only [P,HeavyJumpGeometry.diff,Nat.cast_add,Nat.cast_one]
    ring
  have dz : T 2 w*( (2-1)*(w+2/2)) = F 2 w :=
    div_mul_cancel₀ _ (d_positive (s:=2) (by decide) hw).ne'
  have p2 : P 2=0 := by dsimp [P]; linarith only [dz]
  have p1 : P 1=0 := by
    have e : F 1 w=0 := by change a 1 * h 1 w = 0; rw [a1,zero_mul]
    simp [P,e]
  have p3 : P 3<0 := by
    have v := (div_lt_iff₀ (d_positive (s:=3) (by decide) hw)).mp hlt
    dsimp [P]; linarith only [v]
  have z := HeavyJumpGeometry.below_after_drop c (p1.trans p2.symm) (p3.trans_eq p2.symm) s hs
  rw [p2] at z
  apply (div_lt_iff₀ (d_positive (by omega : 2≤s) hw)).mpr
  exact sub_neg.mp z

/-- Two actual optimal heads are adjacent whenever the smaller one is not a caterpillar. -/
theorem winners_adjacent {m p j : ℕ} {w : ℝ} (hw : 1≤w)
    (hp : wins m p w) (hj : wins m j w) (hp₂ : 2≤p) (hpj : p≤j) : j≤p+1 :=
  nonterminal_heads_adjacent hw hp hj hp₂ hpj

/-- For every n ≤ 24, an optimal binary caterpillar can tie only a three-leaf head. -/
theorem no_small_jump {w : ℝ} {m j : ℕ} (hw : 1≤w) (hm : m+1≤24) (hj : 2≤j)
    (hbin : wins m 1 w) (hbest : wins m j w) : j=2 := by
  by_contra h
  have hj' : 3≤j := by omega
  have hjm := hbest.2.1
  have h2m : 2≤m := by omega
  obtain ⟨at_ref,cref,_,_⟩ := cutoff_four_signs
  have cmref : C 24 (45/2) ≤ C ((m:ℝ)+1) (45/2) := by
    rcases lt_or_eq_of_le (show m≤23 by omega) with hi|hi
    · have v := caterpillar_score_decreases (w:=45/2) (by norm_num) (a:=m) (b:=23) (by omega) hi
      norm_num at v
      exact v.le
    · subst m; norm_num
  have strictref : broomScore m 1 (45/2) < broomScore m j (45/2) :=
    (competition (w:=45/2) (by norm_num) hj hjm).1.mpr
    ((challenger_dominance (by norm_num) at_ref hj').trans (cref.trans_le cmref))
  have heq : broomScore m 1 w = broomScore m j w := le_antisymm
    (hbin.2.2 j (by omega) hjm) (hbest.2.2 1 (by omega) (by omega))
  rcases lt_trichotomy w (45/2) with lt|eq|gt
  · have order : T 3 w < T 2 w := by
      by_contra! hn
      exact (not_lt_of_ge at_ref.le) (challenger_persistence (t:=2) (s:=3) (by norm_num) (by norm_num) hw lt hn)
    have low := challenger_dominance hw order hj'
    have hT2 := (competition hw (s:=2) (by decide) h2m).2.mp (hbin.2.2 2 (by decide) h2m)
    have strict := (competition hw hj hjm).1.mpr (low.trans_le hT2)
    exact strict.ne heq
  · subst w; exact strictref.ne heq
  · have strict := pair_crossing (m:=(m:ℝ)) (t:=1) (s:=(j:ℝ)) (by norm_num)
      (by exact_mod_cast hj) (by exact_mod_cast hjm) (by norm_num) gt (by simpa [broomScore] using strictref.le)
    exact strict.ne (by simpa [broomScore] using heq)

end
end HeavyJump
