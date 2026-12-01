import PhaseCutoff
open HeavyJump Real Set
namespace BroomPhase
def challengerPair (s p q : ℕ) : Box×Box :=
  let X := times (pt (p+s*q)) (logs (p+s*q) q)
  let H := minus X (times (pt p) (logs p q))
  let A := logs (s+1) 1
  (times H (minus A (logs 2 1)),times (pt ((s-1)*(2*p+s*q))) A)
def ahead (s t p q : ℕ) : Bool :=
  let A := challengerPair s p q
  let B := challengerPair t p q
  A.1.l*B.2.l > B.1.u*A.2.u
private lemma challenger_ok {s p q : ℕ} (h : 2≤s) (hq : 0<q) (hp : q≤p) :
    let w := (p:ℝ)/q
    let l := log (1+(s:ℝ))
    Holds (challengerPair s p q).1 ((q:ℝ)*(unit:ℝ)^2*(F s w*l)) ∧
    Holds (challengerPair s p q).2 ((2*(q:ℝ))*unit*(((s:ℝ)-1)*(w+s/2)*l)) := by
  let w := (p:ℝ)/q
  let k := ((p:ℝ)+s*q)
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have ss : (2:ℝ)≤s := by exact_mod_cast h
  have wp : 1≤w := (one_le_div qp).mpr (by exact_mod_cast hp)
  have l := logs_ok (p:=s+1) (q:=1) (by decide) (by omega)
  have t := logs_ok (p:=2) (q:=1) (by decide) (by decide)
  simp only [Nat.cast_add,Nat.cast_one,div_one] at l
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at t
  have A := times_ok (point_ok (p+s*q)) (logs_ok hq (by omega : q≤p+s*q))
  have B := times_ok (point_ok p) (logs_ok hq hp)
  have eq : (↑(p+s*q):ℝ)/q=w+s := by dsimp [w];push_cast;field_simp
  rw [eq] at A
  change Holds _ ((p:ℝ)*(log w*unit)) at B
  have kk : (p:ℝ)≤(p+s*q:ℕ) := by exact_mod_cast (show p≤p+s*q by omega)
  have dom := mul_le_mul kk (mul_le_mul_of_nonneg_right (log_le_log (by linarith : 0<w) (by linarith : w≤w+s)) (Nat.cast_nonneg unit))
    (mul_nonneg (log_nonneg wp) (Nat.cast_nonneg unit)) (Nat.cast_nonneg _)
  have U := minus_ok A B dom
  have lt := minus_ok l t (mul_le_mul_of_nonneg_right (log_le_log (by norm_num) (by linarith : (2:ℝ)≤s+1)) (Nat.cast_nonneg unit))
  have N := times_ok U lt
  have D := times_ok (point_ok ((s-1)*(2*p+s*q))) l
  have logn := log_pos (show (1:ℝ)<1+s by linarith)
  dsimp only
  constructor
  · convert N using 1
    dsimp [F,H,w];push_cast;rw [show (s:ℝ)+1=1+s by ring];field_simp [logn.ne'];ring
  · convert D using 1
    push_cast [Nat.cast_sub (by omega : 1≤s)];rw [show (s:ℝ)+1=1+s by ring];field_simp;ring

lemma ahead_ok {s t p q : ℕ} (hs : 2≤s) (ht : 2≤t) (hq : 0<q) (hp : q≤p) (h : ahead s t p q=true) :
    T t ((p:ℝ)/q)<T s ((p:ℝ)/q) := by
  have S := challenger_ok hs hq hp
  have T := challenger_ok ht hq hp
  have lower := times_ok S.1 T.2
  have upper := times_ok T.1 S.2
  have cmp : (challengerPair t p q).1.u*(challengerPair s p q).2.u<(challengerPair s p q).1.l*(challengerPair t p q).2.l := of_decide_eq_true h
  have v : ((times (challengerPair t p q).1 (challengerPair s p q).2).u:ℝ)<(times (challengerPair s p q).1 (challengerPair t p q).2).l := by exact_mod_cast cmp
  have eq := upper.2.trans_lt (v.trans_le lower.1)
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have W : 1≤(p:ℝ)/q := (one_le_div qp).mpr (by exact_mod_cast hp)
  have pos (k : ℕ) (h : 2≤k) : 0<((k:ℝ)-1)*((p:ℝ)/q+k/2) ∧ 0<log (1+(k:ℝ)) := by
    have h' : (2:ℝ)≤k := by exact_mod_cast h
    exact ⟨mul_pos (by linarith) (by linarith),log_pos (by linarith)⟩
  apply (div_lt_div_iff₀ (pos t ht).1 (pos s hs).1).mpr
  let M : ℝ := ((q:ℝ)*(unit:ℝ)^2)*(2*(q:ℝ)*unit)*log (1+(s:ℝ))*log (1+(t:ℝ))
  have up : (0:ℝ)<unit := by norm_num [unit]
  have mp : 0<M := mul_pos (mul_pos (mul_pos (mul_pos qp (pow_pos up _)) (mul_pos (by linarith) up)) (pos s hs).2) (pos t ht).2
  apply lt_of_mul_lt_mul_right (a:=M) _ mp.le
  dsimp only [M];convert eq using 1 <;> ring
private theorem omegaLo : ahead 2 3 22733710878 1000000000=true := by decide +kernel
private theorem omegaHi : ahead 3 2 22733710879 1000000000=true := by decide +kernel
theorem omega_unique :
    ∃ w∈Ioo (22733710878/1000000000:ℝ) (22733710879/1000000000),
      T 2 w=T 3 w ∧ ∀ v,1≤v → T 2 v=T 3 v → v=w := by
  let a : ℝ := 22733710878/1000000000
  let b : ℝ := 22733710879/1000000000
  have l : T 3 a<T 2 a := by simpa [a] using ahead_ok (by decide) (by decide) (by decide) (by decide) omegaLo
  have u : T 2 b<T 3 b := by simpa [b] using ahead_ok (by decide) (by decide) (by decide) (by decide) omegaHi
  have C (s : ℝ) (hs : 2≤s) : ContinuousOn (T s) (Icc a b) := by
    intro x hx;have ha := hx.1
    have xp : 0<x := by dsimp [a] at ha;linarith
    have nz : (s-1)*(x+s/2)≠0 := (mul_pos (by linarith) (by linarith)).ne'
    apply ContinuousAt.continuousWithinAt
    unfold T F H;fun_prop (disch := first | assumption | positivity | linarith | exact (log_pos (show 1<1+s by linarith)).ne')
  have c := (C 2 le_rfl).sub (C 3 (by norm_num))
  obtain ⟨w,mem,e⟩ := intermediate_value_Icc' (show a≤b by dsimp [a,b];norm_num) c
    (show (0:ℝ)∈Icc _ _ from ⟨(sub_neg.mpr u).le,(sub_pos.mpr l).le⟩)
  have e := sub_eq_zero.mp e
  have lo : a<w := lt_of_le_of_ne mem.1 (fun eq=>by rw [←eq] at e;exact l.ne e.symm)
  have hi : w<b := lt_of_le_of_ne mem.2 (fun eq=>by rw [eq] at e;exact u.ne e)
  refine ⟨w,⟨lo,hi⟩,e,?_⟩
  intro v hv eq;rcases lt_trichotomy v w with lt|same|lt
  · exact False.elim ((challenger_persistence (by norm_num : (2:ℝ)≤2) (by norm_num : (2:ℝ)<3) hv lt eq.le).ne e)
  · exact same
  · have w1 : 1≤w := by dsimp [a] at lo;linarith
    exact False.elim ((challenger_persistence (by norm_num : (2:ℝ)≤2) (by norm_num : (2:ℝ)<3) w1 lt e.le).ne eq)
end BroomPhase
