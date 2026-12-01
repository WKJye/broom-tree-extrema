import PhaseTerminal
open HeavyJumpGeometry Real HeavyJump
namespace BroomPhase
lemma propagation {f : ℕ→ℝ} (c : ThirdNegative f) {p : ℕ} (hp : 2≤p)
    (left : f (p-1)≤f p) (right : f (p+1)≤f p) (k : ℕ) :
    diff f (p+1+k)<0 ∧ diff f (p+1+k)<diff f (p+k) := by
  induction k with
  | zero =>
    have h := c (p-1) (by omega)
    change (diff f ((p-1)+2)-diff f ((p-1)+1))-(diff f ((p-1)+1)-diff f (p-1))<0 at h
    rw [show p-1+1=p by omega,show p-1+2=p+1 by omega] at h
    have l : 0≤diff f (p-1) := by dsimp [diff];rw [show p-1+1=p by omega];linarith
    have r : diff f p≤0 := by dsimp [diff];linarith
    simp only [Nat.add_zero];constructor <;> linarith
  | succ k ih =>
    have h := c (p+k) (by omega)
    change (diff f ((p+k)+2)-diff f ((p+k)+1))-(diff f ((p+k)+1)-diff f (p+k))<0 at h
    rw [show p+k+1=p+1+k by omega,show p+k+2=p+1+(k+1) by omega] at h
    rw [show p+(k+1)=p+1+k by omega];constructor <;> linarith [ih.1,ih.2]

lemma local_max {f : ℕ→ℝ} (c : ThirdNegative f) {m p : ℕ} (hp : 2≤p) (hm : p≤m)
    (first : f 1<f p) (left : f (p-1)<f p) (right : p<m → f (p+1)<f p) :
    ∀ i,1 ≤ i → i≤m → i≠p → f i<f p := by
  have prev (i : ℕ) (hi : 1 ≤ i) (hip : i<p) : f i<f p := by
    by_contra! bad
    let S := Finset.Icc 1 (p-1)
    have m1 : 1∈S := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    obtain ⟨q,qm,maxq⟩ := S.exists_max_image f ⟨1,m1⟩
    obtain ⟨ql,qu⟩ := Finset.mem_Icc.mp qm
    have fq := bad.trans (maxq i (Finset.mem_Icc.mpr ⟨hi,by omega⟩))
    have q1 : q≠1 := by intro e;rw [e] at fq;linarith
    have qn : q≠p-1 := by intro e;rw [e] at fq;linarith
    have l := maxq (q-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    have r := maxq (q+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    have drop := (propagation c (by omega : 2≤q) l r (p-1-(q+1))).1
    rw [show q+1+(p-1-(q+1))=p-1 by omega,diff,show p-1+1=p by omega] at drop
    linarith
  intro i hl hu ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact prev i hl h
  have r := right (by omega)
  have upper (k : ℕ) : f (p+1+k)<f p := by
    induction k with
    | zero => simpa using r
    | succ k ih =>
      have drop := (propagation c hp left.le r.le k).1
      exact (sub_neg.mp drop).trans ih
  simpa only [show p+1+(i-(p+1))=i by omega] using upper (i-(p+1))

theorem score_local {m p : ℕ} {w : ℝ} (hw : 1≤w) (hp : 2≤p) (hm : p≤m)
    (a : broomScore m p w<broomScore m 1 w) (b : broomScore m p w<broomScore m (p-1) w)
    (d : p<m → broomScore m p w<broomScore m (p+1) w) : Strict m p w := by
  let r := broomScore m p w
  let Z := fun j : ℕ=>F j w+r*HeavyJumpGeometry.B m j w
  have den (i : ℕ) (hi : i≤m) : 0<HeavyJumpGeometry.B m i w := by
    have lt : (i:ℝ)≤m := by exact_mod_cast hi
    dsimp [HeavyJumpGeometry.B];apply mul_pos <;> linarith [show (0:ℝ) ≤ i by positivity]
  have eq : Z p=HeavyJump.H m w := by
    dsimp [Z,r,broomScore,HeavyMono.score];rw [show HeavyMono.massDen m p w=HeavyJumpGeometry.B m p w by rfl,div_mul_cancel₀ _ (den p hm).ne']
    dsimp [HeavyMono.numer,F,HeavyMono.f,H,HeavyMono.a,HeavyMono.h];ring
  have iff (i : ℕ) (hi : i≤m) : Z i<Z p ↔ broomScore m p w<broomScore m i w := by
    rw [eq]
    change _ ↔ r<(HeavyJump.H m w-F i w)/HeavyJumpGeometry.B m i w
    rw [lt_div_iff₀ (den i hi)]
    change F i w+r*HeavyJumpGeometry.B m i w<HeavyJump.H m w ↔ r*HeavyJumpGeometry.B m i w<HeavyJump.H m w-F i w
    constructor <;> intro h <;> linarith
  have cur : ThirdNegative Z := by
    intro i hi
    convert numerator_third_negative hw i hi using 1
    dsimp [Z,diff,HeavyJumpGeometry.B];push_cast;ring
  refine ⟨by omega,hm,fun i l u ne=>(iff i u).mp ?_⟩
  exact local_max cur hp hm ((iff 1 (by omega)).mpr a) ((iff (p-1) (by omega)).mpr b)
    (fun h=>(iff (p+1) (by omega)).mpr (d h)) i l u ne
end BroomPhase
