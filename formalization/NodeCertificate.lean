import WrongRoot

noncomputable section
open Set Real Broom
namespace WeightedBroom.Structure

theorem child_slopes {w r : ℝ} (hw : 1≤w) {d : ℕ} (hd : 2≤d) (K : ℕ) :
    Broom.StrictSlopeOn (Child w r d) K := by
  have adj (i : ℕ) (hi : 1 ≤ i) :
      Child w r d (i+2)-Child w r d (i+1) < Child w r d (i+1)-Child w r d i := by
    linarith [child_mid w r hw hd hi (fun _ hj => value_midpoint hw r hj)]
  intro i j hi hij _
  obtain ⟨n,rfl⟩ : ∃ n, j=i+1+n := ⟨j-(i+1),by omega⟩
  induction n with
  | zero => exact adj i hi
  | succ n ih => exact (adj (i+1+n) (by omega)).trans (ih (by omega) (by omega))

@[simp] theorem mass_one (j : ℕ) : M 1 j=(j:ℝ) := by dsimp [M]; ring
@[simp] theorem child_one_one (r : ℝ) (d : ℕ) : Child 1 r d 1=0 := by simp [Child,V,h]

private theorem ordinary_merge {r : ℝ} {d : ℕ} (hd : 2≤d) (q : ℕ)
    (s : Fin (q+1)→ℕ) (hs : ∀ i, 1≤s i) :
    Child 1 r d ((∑ i,s i)-q) ≤ ∑ i,Child 1 r d (s i) := by
  cases q with
  | zero => simp
  | succ q =>
    have hd' : 2≤q+1+1 := by omega
    have H := (Broom.fin_partition (Child 1 r d) hd' s hs
      (child_slopes (w:=1) le_rfl hd _)).1
    have tot := Broom.Tree.arity_le_sum hs
    have E : (∑ i,s i)-(q+1+1)+1=(∑ i,s i)-(q+1) := by omega
    simpa [E] using H

private theorem mix {w r : ℝ} (hw : 1≤w) {d K b : ℕ} (hd : 2≤d)
    (hb : 1≤b) (hbK : b≤K) :
    let f := fun i => Child w r d i + Child 1 r d (K+1-i)
    min (f 1) (f K) ≤ f b ∧ (f b ≤ min (f 1) (f K) → b=1 ∨ b=K) := by
  let f := fun i => Child w r d i + Child 1 r d (K+1-i)
  refine Broom.min_endpoints f (by omega) ?_ hb hbK
  intro x hx hxK
  have C := child_mid w r hw hd (show 1≤x-1 by omega)
    (fun _ hj => value_midpoint hw r hj)
  let y := K-x
  have hy : 1≤y := by dsimp [y]; omega
  have C' := child_mid 1 r le_rfl hd hy (fun _ hj => value_midpoint le_rfl r hj)
  have e1 : x-1+1=x := by omega
  have e2 : x-1+2=x+1 := by omega
  have e3 : K+1-(x-1)=y+2 := by dsimp [y]; omega
  have e4 : K+1-(x+1)=y := by dsimp [y]; omega
  have e5 : K+1-x=y+1 := by dsimp [y]; omega
  rw [e1,e2] at C
  dsimp [f]; rw [e3,e4,e5]
  linarith only [C,C']

/-- Bellman inequality and rigidity for every possible ordered marked root.
Exactly one child carries the heavy leaf, all q+1 other children are light. -/
theorem node_certificate {w r : ℝ} (hw : 1<w) (hr : 0<r) (q b : ℕ) (hb : 1≤b)
    (s : Fin (q+1)→ℕ) (hs : ∀ i,1≤s i) :
    let n:=b+∑ i,s i
    let score:= V w r b+(∑ i, V 1 r (s i))+
      (h (M w n)-h (M w b)-(∑ i,h (s i)))/Real.log ((q:ℝ)+2)-r*M w n
    V w r n≤score ∧ (V w r n=score → (∀ i,s i=1) ∧ (b=1 ∨ q=0)) := by
  let T := ∑ i,s i
  let n := b+T
  let d := q+2
  let K := n-d+1
  have hd : 2≤d := by dsimp [d]; omega
  have hT : q+1≤T := Broom.Tree.arity_le_sum hs
  have hdn : d≤n := by dsimp [d,n]; omega
  have hbK : b≤K := by dsimp [K,n,d]; omega
  have hK : 1≤K := hb.trans hbK
  have ek : K+1-b=T-q := by dsimp [K,n,d]; omega
  have dn : d+K-1=n := by dsimp [K]; omega
  let f := fun i => Child w r d i + Child 1 r d (K+1-i)
  let z := h (M w n)/log d-r*M w n
  let total := Child w r d b+(∑ i,Child 1 r d (s i))+z
  have EqS : total=V w r b+(∑ i,V 1 r (s i))+
      (h (M w n)-h (M w b)-(∑ i,h (s i)))/Real.log ((q:ℝ)+2)-r*M w n := by
    dsimp [total,Child,z,d]
    simp only [mass_one,Finset.sum_sub_distrib,← Finset.sum_div,Nat.cast_add,Nat.cast_ofNat,sub_div]
    ring
  change V w r n≤_ ∧ (V w r n=_ → _)
  rw [← EqS]
  have small : f b+z≤total := by
    dsimp [f,total]; rw [ek]
    linarith only [ordinary_merge (r:=r) hd q s hs]
  have edge := mix (r:=r) hw.le hd hb hbK
  change min (f 1) (f K)≤f b ∧ (f b≤min (f 1) (f K)→b=1 ∨ b=K) at edge
  have cc : f K+z=Cost w r n d := by
    have e : M w K=M w n-d+1 := by
      dsimp [M,K]; rw [Nat.cast_add,Nat.cast_sub hdn,Nat.cast_one]; ring
    change Child w r d K + Child 1 r d (K+1-K) + z = _
    rw [show K+1-K=1 by omega,child_one_one,add_zero]
    dsimp only [Child,z,Cost]; rw [e]; change _ = V w r K + _ - _; ring
  have ww : f 1+z=wrong w r d K := by
    have e : M w n=w+(K:ℝ)+d-2 := by
      have e' : (K:ℝ)=(n:ℝ)-d+1 := by
        dsimp [K]; rw [Nat.cast_add,Nat.cast_sub hdn,Nat.cast_one]
      dsimp [M]; rw [e']; ring
    dsimp only [f,z,wrong]; rw [e]
    simp only [Nat.add_sub_cancel,Child,mass_one,V,Nat.cast_one,show M w 1=w by simp [M]]
    ring
  have correct := depth_choice w r hw.le (hd.trans hdn)
    (fun _ hj => value_midpoint hw.le r hj) hd hdn
  have bad := wrong_bound hw hr hd K hK
  rw [dn] at bad
  have e1 : V w r n≤f 1+z := ww ▸ bad.1
  have e2 : V w r n≤f K+z := cc ▸ correct.1
  have m : V w r n≤ min (f 1) (f K) + z := by rw [← min_add_add_right]; exact le_min e1 e2
  have bd := (m.trans (add_le_add_right edge.1 z)).trans small
  refine ⟨bd,?_⟩
  intro he
  have eb : b=K := by
    rcases edge.2 (by linarith only [he,small,m]) with eb | eb
    · by_contra hne
      have hK2 : 2≤K := by simpa [eb] using (show 1<K by omega)
      have rr := bad.2 hK2
      rw [← ww] at rr
      have ssm := small
      rw [eb] at ssm
      linarith only [rr,he,ssm]
    · exact eb
  have equal : T=q+1 := by dsimp [K,n,d] at eb; omega
  have sing (i : Fin (q+1)) : s i=1 := by
    by_contra hh
    have a := Finset.sum_lt_sum (s:=Finset.univ) (f:=fun _ : Fin (q+1) => 1) (g:=s)
      (fun j _ => hs j) ⟨i,Finset.mem_univ _, by change 1 < s i; have := hs i; omega⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at a
    change q+1<T at a; omega
  refine ⟨sing, ?_⟩
  have ez : Cost w r n d≤V w r n := by
    rw [← cc,← eb]
    linarith only [he,small]
  rcases correct.2 ez with hu|ht
  · right; dsimp [d] at hu; omega
  · left; dsimp [K] at eb; omega

end WeightedBroom.Structure
