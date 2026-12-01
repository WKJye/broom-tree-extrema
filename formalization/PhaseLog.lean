import JumpThreshold
open Real Finset
namespace BroomPhase
/-- A fixed unit, with 100 binary fractional digits. -/
def unit : ℕ := 2^100
def depth : ℕ := 104
def horner (p q k n : ℕ) : ℕ :=
  (Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>0)
    (fun _ prev j => funResult p q j (prev (j+1))) n) k
where
  funResult (p q j value : ℕ) := p*(unit+j*value)/(q*j)
noncomputable def poly (x : ℝ) (k : ℕ) (n : ℕ) : ℝ :=
  ∑ j∈range n,x^(j+1)/((k:ℝ)+j)

lemma poly_succ (x : ℝ) (k n : ℕ) : poly x k (n+1)=x*(1/k+poly x (k+1) n) := by
  unfold poly;rw [sum_range_succ',mul_add,mul_sum];simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,zero_add,pow_one]
  rw [add_comm];congr 1
  · ring
  · apply sum_congr rfl;intro i hi
    rw [pow_succ];push_cast;ring_nf
lemma alg_bound (p q k n : ℕ) (hk : 0<k) (hq : 0<q) (hp : p*2≤q) :
    let x : ℝ := (p:ℝ)/q
    (horner p q k n:ℝ)≤unit*poly x k n ∧ unit*poly x k n≤horner p q k n+2 := by
  induction n generalizing k with
  | zero => simp [horner,poly]
  | succ n ih =>
    have b := ih (k+1) (by omega)
    have pos : 0<q*k := Nat.mul_pos hq hk
    let a := horner p q (k+1) n
    let v := horner p q k (n+1)
    have lo := Nat.div_mul_le_self (p*(unit+k*a)) (q*k)
    have hi := Nat.lt_mul_div_succ (p*(unit+k*a)) pos
    change v*(q*k)≤p*(unit+k*a) at lo
    change p*(unit+k*a)<q*k*(v+1) at hi
    have e1 : (v:ℝ)*((q:ℝ)*k)≤p*((unit:ℝ)+k*a) := by exact_mod_cast lo
    have e2 : (p:ℝ)*((unit:ℝ)+k*a)<q*k*(v+1:ℝ) := by exact_mod_cast hi
    have q0 : 0<(q:ℝ) := by exact_mod_cast hq
    have k0 : 0<(k:ℝ) := by exact_mod_cast hk
    have cap : (p:ℝ)*2≤q := by exact_mod_cast hp
    dsimp only at b ⊢
    rw [poly_succ]
    change (a:ℝ)≤unit*poly _ (k+1) n ∧ unit*poly _ (k+1) n≤a+2 at b
    change (v:ℝ)≤_ ∧ _≤(v:ℝ)+2
    have iden : (unit:ℝ)*((p:ℝ)/q)*(1/k+poly ((p:ℝ)/q) (k+1) n)*(q*k)=p*(unit+k*(unit*poly ((p:ℝ)/q) (k+1) n)) := by field_simp;ring
    rw [←mul_assoc]
    constructor
    · apply le_of_mul_le_mul_right (a:=(q:ℝ)*k) _ (mul_pos q0 k0)
      rw [iden];exact e1.trans (by gcongr;exact b.1)
    · apply le_of_mul_le_mul_right (a:=(q:ℝ)*k) _ (mul_pos q0 k0)
      rw [iden]
      have up := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b.2 k0.le) (Nat.cast_nonneg p)
      nlinarith only [e2,up,mul_le_mul_of_nonneg_right cap k0.le]

lemma log_core (p q : ℕ) (hq : 0<q) (hp : p*2≤q) :
    let x : ℝ := (p:ℝ)/q
    (horner p q 1 depth:ℝ)-1 ≤ -log (1-x)*unit ∧
    -log (1-x)*unit ≤ horner p q 1 depth+3 := by
  let x : ℝ := (p:ℝ)/q
  have q0 : 0<(q:ℝ) := by exact_mod_cast hq
  have rangeX : 0≤x ∧ x≤1/2 := ⟨by dsimp [x];positivity,(div_le_iff₀ q0).mpr (by linarith only [show (p:ℝ)*2≤q by exact_mod_cast hp])⟩
  have err := Real.abs_log_sub_add_sum_range_le (show |x|<1 by rw [abs_of_nonneg rangeX.1];linarith [rangeX.2]) depth
  rw [abs_of_nonneg rangeX.1] at err
  have pol : ∑ i ∈ Finset.range depth, x^(i+1)/((i:ℝ)+1) = poly x 1 depth := by
    simp only [poly,Nat.cast_one,add_comm]
  rw [pol] at err
  have cap : x^(depth+1)/(1-x)≤1/(unit:ℝ) := by
    apply (div_le_iff₀ (by linarith [rangeX.2] : 0<1-x)).mpr
    apply (pow_le_pow_left₀ rangeX.1 rangeX.2 _).trans
    have e : ((1/2:ℝ)^(depth+1))*(unit:ℝ)≤1/2 := by norm_num [depth,unit]
    have positive : 0<(unit:ℝ) := by norm_num [unit]
    rw [one_div_mul_eq_div];apply (le_div_iff₀ positive).mpr;linarith [rangeX.2]
  have h := abs_le.mp (err.trans cap)
  have b := alg_bound p q 1 depth (by decide) hq hp
  have pos : 0<(unit:ℝ) := by norm_num [unit]
  have f := mul_le_mul_of_nonneg_right h.1 pos.le
  have g := mul_le_mul_of_nonneg_right h.2 pos.le
  field_simp [pos.ne'] at f g
  dsimp only at b;change _ ≤ -log (1-x)*unit ∧ -log (1-x)*unit ≤ _
  change (horner p q 1 depth:ℝ)≤unit*poly x 1 depth ∧ _≤_ at b
  constructor <;> nlinarith only [f,g,b.1,b.2]

/-- The scaled logarithm of a rational number, allowing an integer choice of power of two. -/
def logInt (p q k : ℕ) : ℤ := (k:ℤ)*(horner 1 2 1 depth:ℤ)-(horner (2^k*q-p) (2^k*q) 1 depth:ℤ)
def leLog (p q k : ℕ) : ℤ := logInt p q k-k-3
def geLog (p q k : ℕ) : ℤ := logInt p q k+3*k+1

lemma scaled_log (p q k : ℕ) (hq : 0<q) (hl : 2^k*q≤2*p) (hu : p≤2^k*q) :
    (leLog p q k:ℝ)≤log ((p:ℝ)/q)*unit ∧ log ((p:ℝ)/q)*unit≤geLog p q k := by
  let d := 2^k*q
  have dp : 0<d := Nat.mul_pos (by positivity) hq
  have h := log_core (d-p) d dp (by dsimp [d] at *;omega)
  have b := log_core 1 2 (by decide) (by decide)
  have ep : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have eq : (0:ℝ)<q := by exact_mod_cast hq
  have ed : (0:ℝ)<d := by exact_mod_cast dp
  have e : 1-((d-p:ℕ):ℝ)/d=(p:ℝ)/d := by rw [Nat.cast_sub (show p≤d from hu)];field_simp
  dsimp only at b h;rw [e] at h
  have two : (1:ℝ)-1/2=2⁻¹ := by norm_num
  simp only [Nat.cast_one,Nat.cast_ofNat] at b;rw [two,log_inv,neg_neg] at b
  have de : (d:ℝ)=2^k*(q:ℝ) := by dsimp [d];push_cast;ring
  have lg : log ((p:ℝ)/d)=log ((p:ℝ)/q)-(k:ℝ)*log 2 := by
    rw [log_div ep.ne' ed.ne',de,log_mul (by positivity) eq.ne',log_pow,log_div ep.ne' eq.ne'];ring
  rw [lg] at h
  dsimp only [leLog,geLog,logInt];push_cast;change _≤_ ∧ _≤_
  have l := mul_le_mul_of_nonneg_left b.1 (show 0≤(k:ℝ) by positivity)
  have u := mul_le_mul_of_nonneg_left b.2 (show 0≤(k:ℝ) by positivity)
  dsimp [d] at h
  constructor <;> nlinarith only [l,u,h.1,h.2]
end BroomPhase
