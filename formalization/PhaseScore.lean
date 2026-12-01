import PhaseLog
noncomputable section
open Real
namespace BroomPhase
structure Box where
  l : ℕ
  u : ℕ
  deriving Inhabited, Repr
def Holds (b : Box) (x : ℝ) : Prop := (b.l:ℝ)≤x ∧ x≤b.u
def pt (n : ℕ) : Box := ⟨n,n⟩
def plus (a b : Box) : Box := ⟨a.l+b.l,a.u+b.u⟩
def times (a b : Box) : Box := ⟨a.l*b.l,a.u*b.u⟩
def minus (a b : Box) : Box := ⟨a.l-b.u,a.u-b.l⟩
lemma point_ok (n : ℕ) : Holds (pt n) n := ⟨le_rfl,le_rfl⟩
lemma plus_ok {a b x y} (A : Holds a x) (B : Holds b y) : Holds (plus a b) (x+y) := by
  dsimp [Holds,plus];push_cast;exact ⟨add_le_add A.1 B.1,add_le_add A.2 B.2⟩
lemma times_ok {a b x y} (A : Holds a x) (B : Holds b y) : Holds (times a b) (x*y) := by
  dsimp [Holds,times];push_cast
  exact ⟨mul_le_mul A.1 B.1 (by positivity) ((Nat.cast_nonneg _).trans A.1),
    mul_le_mul A.2 B.2 ((Nat.cast_nonneg _).trans B.1) (by positivity)⟩
lemma minus_ok {a b x y} (A : Holds a x) (B : Holds b y) (h : y≤x) : Holds (minus a b) (x-y) := by
  have bl : (b.l:ℝ)≤a.u := B.1.trans (h.trans A.2)
  have bn : b.l≤a.u := by exact_mod_cast bl
  dsimp [Holds,minus];rw [Nat.cast_sub bn]
  refine ⟨?_,sub_le_sub A.2 B.1⟩
  rcases le_total b.u a.l with l|u
  · rw [Nat.cast_sub l];exact sub_le_sub A.1 B.2
  · rw [Nat.sub_eq_zero_of_le u,Nat.cast_zero];linarith

def capped (a : ℕ) : ℕ→ℕ
  | 0 => 0
  | k+1 => if 2^(k+1)≤a then k+1 else capped a k
lemma capped_eq {a : ℕ} (ha : a≠0) (k : ℕ) : capped a k=min a.log2 k := by
  induction k with
  | zero => simp [capped]
  | succ k ih =>
    rw [capped];split_ifs with h
    · exact (min_eq_right ((Nat.le_log2 ha).mpr h)).symm
    · have no : ¬k+1≤a.log2 := fun he=>h ((Nat.le_log2 ha).mp he)
      rw [ih,min_eq_left (by omega : a.log2≤k),min_eq_left (by omega : a.log2≤k+1)]
def shift (p q : ℕ) :=
  let a := p/q
  (if a<2^26 then capped a 26 else a.log2)+1
lemma shift_eq {p q : ℕ} (h : p/q≠0) : shift p q=(p/q).log2+1 := by
  unfold shift;dsimp only;split_ifs with u
  · rw [capped_eq h,min_eq_left ((Nat.log2_lt h).mpr u).le]
  · rfl
def logs (p q : ℕ) : Box :=
  let k := shift p q
  ⟨(leLog p q k).toNat,(geLog p q k).toNat⟩
lemma logs_ok {p q : ℕ} (hq : 0<q) (hp : q≤p) : Holds (logs p q) (log ((p:ℝ)/q)*unit) := by
  have n : p/q≠0 := (Nat.div_pos hp hq).ne'
  have l := (Nat.le_div_iff_mul_le hq).mp (Nat.log2_self_le n)
  have u := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_log2_self (n:=p/q))
  have hl : 2^(shift p q)*q≤2*p := by rw [shift_eq n,pow_succ];linarith only [Nat.mul_le_mul_left 2 l]
  have b := scaled_log p q (shift p q) hq hl (by rw [shift_eq n];exact u.le)
  have z : 0≤log ((p:ℝ)/q)*unit := mul_nonneg (log_nonneg ((one_le_div (by exact_mod_cast hq)).mpr (by exact_mod_cast hp))) (by positivity)
  dsimp [Holds,logs]
  have castEq {z : ℤ} (h : 0≤z) : (z.toNat:ℝ)=(z:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg h)
  constructor
  · by_cases h : 0≤leLog p q (shift p q)
    · rw [castEq h];exact b.1
    · rw [Int.toNat_eq_zero.mpr (le_of_not_ge h),Nat.cast_zero];exact z
  · rw [castEq (show 0≤geLog p q (shift p q) by exact_mod_cast (z.trans b.2))];exact b.2

def gapTerms (m s p q : ℕ) : Box×Box :=
  let M := times (pt (p+m*q)) (logs (p+m*q) q)
  let A := times (pt (p+s*q)) (logs (p+s*q) q)
  let W := times (pt p) (logs p q)
  (minus M A,minus A W)
def numbers (m s p q : ℕ) : Box×Box :=
  let v := gapTerms m s p q
  let ls := logs (s+1) 1
  (plus (times v.1 ls) (times v.2 (logs 2 1)),times (pt ((m-s+1)*(2*p+(m+s)*q))) ls)

/-- A strict score comparison, by integer arithmetic alone. -/
def beats (m s t p q : ℕ) : Bool :=
  let a := numbers m s p q
  let b := numbers m t p q
  a.1.u*b.2.u < b.1.l*a.2.l

private def weight (p q : ℕ) : ℝ := (p:ℝ)/q
private def hlog (a x : ℝ) := (x+a)*log (x+a)
private lemma hlog_mono {x a b : ℝ} (hx : 1≤x) (ha : 0≤a) (hab : a≤b) :
    hlog a x≤hlog b x := by
  apply mul_le_mul (by linarith) (log_le_log (by linarith) (by linarith)) (log_nonneg (by linarith)) (by linarith)
private lemma term_ok {p q : ℕ} (hq : 0<q) (hp : q≤p) (s : ℕ) :
    Holds (times (pt (p+s*q)) (logs (p+s*q) q)) (q*unit*hlog s (weight p q)) := by
  have b := times_ok (point_ok (p+s*q)) (logs_ok hq (by omega : q≤p+s*q))
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  convert b using 1
  dsimp [hlog,weight];push_cast
  rw [show ((p:ℝ)+s*q)/q=p/q+s by field_simp]
  field_simp;ring

lemma number_bounds {m s p q : ℕ} (hs : 1≤s) (hm : s≤m) (hq : 0<q) (hp : q≤p) :
   let w := weight p q
   let l := log (1+(s:ℝ))
   Holds (numbers m s p q).1 ((q:ℝ)*unit^2*(HeavyMono.numer m s w*l)) ∧
   Holds (numbers m s p q).2 ((2*(q:ℝ))*unit*(HeavyMono.massDen m s w*l)) := by
  let w := weight p q
  have q0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hw : 1≤w := (one_le_div q0).mpr (by exact_mod_cast hp)
  have s0 : (0:ℝ)≤s := by positivity
  have hsm : (s:ℝ)≤m := by exact_mod_cast hm
  have hM := term_ok hq hp m
  have hS := term_ok hq hp s
  have hW := term_ok hq hp 0
  simp only [Nat.zero_mul,Nat.add_zero,Nat.cast_zero] at hW
  have factor : 0≤(q:ℝ)*unit := by positivity
  have A := minus_ok hM hS (mul_le_mul_of_nonneg_left (hlog_mono hw s0 hsm) factor)
  have B := minus_ok hS hW (mul_le_mul_of_nonneg_left (hlog_mono hw le_rfl s0) factor)
  have l := logs_ok (p:=s+1) (q:=1) (by decide) (by omega)
  have t := logs_ok (p:=2) (q:=1) (by decide) (by decide)
  simp only [Nat.cast_add,Nat.cast_one,div_one] at l
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at t
  have N := plus_ok (times_ok A l) (times_ok B t)
  have D := times_ok (point_ok ((m-s+1)*(2*p+(m+s)*q))) l
  have sl : (1:ℝ)≤s := by exact_mod_cast hs
  have Ls : log (1+(s:ℝ))≠0 := (log_pos (by linarith)).ne'
  dsimp only
  constructor
  · convert N using 1
    dsimp [HeavyMono.numer,HeavyMono.h,HeavyMono.f,HeavyMono.a,hlog,w,weight]
    rw [show (s:ℝ)+1=1+s by ring];field_simp [Ls,q0.ne'];ring
  · convert D using 1
    dsimp [HeavyMono.massDen,weight];push_cast [Nat.cast_sub hm]
    rw [show (s:ℝ)+1=1+s by ring];field_simp;ring

theorem beats_sound {m s t p q : ℕ} (hs : 1≤s) (hsm : s≤m) (ht : 1≤t) (htm : t≤m)
    (hq : 0<q) (hp : q≤p) (cert : beats m s t p q=true) :
    HeavyJump.broomScore m s ((p:ℝ)/q)<HeavyJump.broomScore m t ((p:ℝ)/q) := by
  let w := weight p q
  have S := number_bounds hs hsm hq hp
  have T := number_bounds ht htm hq hp
  have A := times_ok S.1 T.2
  have B := times_ok T.1 S.2
  have strict : (numbers m s p q).1.u*(numbers m t p q).2.u < (numbers m t p q).1.l*(numbers m s p q).2.l :=
    of_decide_eq_true cert
  have mid : ((times (numbers m s p q).1 (numbers m t p q).2).u:ℝ)<
      (times (numbers m t p q).1 (numbers m s p q).2).l := by exact_mod_cast strict
  have d := A.2.trans_lt (mid.trans_le B.1)
  have ss : (1:ℝ)≤s := by exact_mod_cast hs
  have tt : (1:ℝ)≤t := by exact_mod_cast ht
  have sm : (s:ℝ)≤m := by exact_mod_cast hsm
  have tm : (t:ℝ)≤m := by exact_mod_cast htm
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have wp : 1≤w := (one_le_div qp).mpr (by exact_mod_cast hp)
  have denom {a : ℝ} (ha : 1≤a) (ham : a≤m) : 0<HeavyMono.massDen m a w := by
    dsimp [HeavyMono.massDen];apply mul_pos <;> linarith
  apply (div_lt_div_iff₀ (denom ss sm) (denom tt tm)).mpr
  have sl := log_pos (show (1:ℝ)<1+s by linarith)
  have tl := log_pos (show (1:ℝ)<1+t by linarith)
  let mult : ℝ := ((q:ℝ)*(unit:ℝ)^2)*(2*(q:ℝ)*unit)*log (1+(s:ℝ))*log (1+(t:ℝ))
  have up : 0<(unit:ℝ) := by norm_num [unit]
  have mp : 0<mult := by exact mul_pos (mul_pos (mul_pos (mul_pos qp (pow_pos up _)) (mul_pos (by linarith) up)) sl) tl
  apply lt_of_mul_lt_mul_right (a:=mult) _ mp.le
  dsimp only [mult,w,weight] at *
  convert d using 1 <;> ring
end BroomPhase
