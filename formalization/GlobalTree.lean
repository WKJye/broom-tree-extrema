import MarkedBridge
import NodeCertificate
import JumpLast

open Real Finset
namespace WeightedBroom.Marked
noncomputable section
open Structure
theorem rule_valid {w r : ℝ} (hw : 1<w) (hr : 0<r) : NodeRule w r :=
  fun q b hb s hs => node_certificate hw hr q b hb s hs

/-- Every globally optimal marked tree is a broom with its marked leaf in the head. -/
theorem every_global_minimum {w : ℝ} (hw : 1<w) (t : Tree) (hn : 2≤t.leaves)
    (best : ∀ u : Tree, u.leaves=t.leaves → t.J w ≤ u.J w) : t.deepBroom :=
  global_of_node_rule hw (fun _ hr _ => rule_valid hw hr) t hn best

/-- Attainment over all marked rooted trees, with no a priori restriction on their degrees. -/
theorem global_minimum_exists {w : ℝ} (hw : 1<w) (n : ℕ) (hn : 2≤n) :
    ∃ t : Tree, t.leaves=n ∧ t.deepBroom ∧ ∀ u : Tree, u.leaves=n → t.J w ≤ u.J w :=
  exists_best_of_rule hw (fun _ hr _ => rule_valid hw hr) n hn

theorem canonical_pieces (w : Weight) (t k : ℕ) :
    (canonical t k).A w.val = nodeNum t (Heavy.leaves w (t+(k+1))) ∧
    (canonical t k).B w.val = den t (Heavy.leaves w (t+(k+1))) := by
  induction t with
  | zero =>
    constructor <;> simp [canonical,bush,Tree.A,Tree.B,block,Tree.leaves,nodeNum,den,M,h] <;> ring_nf
  | succ t ih =>
    rw [Nat.succ_add,Heavy.leaves]
    constructor
    · simp only [canonical,peel,Tree.A,Tree.B,block,Tree.leaves,Broom.Tree.A_leaf,
        Broom.Tree.leaves_leaf,Finset.sum_const_zero,add_zero,canonical_size,nodeNum,Heavy.mass_leaves,ih.1]
      simp [Heavy.oneW, M,h]; ring_nf
    · simp [canonical,peel,Tree.B,den,Heavy.leaves,Heavy.oneW,M,ih.2]; ring_nf

theorem canonical_score (w : Weight) (t k : ℕ) :
    Real.log 2 * (canonical t k).J w.val = HeavyMono.score (t+(k+1) : ℕ) (k+1 : ℕ) w.val := by
  have H := Heavy.candidate_is_node_score w t (k+1) (by omega)
  rw [Tree.J,(canonical_pieces w t k).1,(canonical_pieces w t k).2,H]
  simp [Heavy.candidate,HeavyMono.score,HeavyMono.massDen,HeavyMono.numer,HeavyMono.f,
    HeavyMono.h,HeavyMono.a,Heavy.H,Heavy.a,Heavy.denom,h,add_comm]

/-- The global minimum among *all* trees with m+1 leaves has exactly the same
head-size set as the finite score optimization, whenever the marked weight is >1. -/
theorem head_wins_iff {m s : ℕ} (hs : 1≤s) (hm : s≤m) {w : ℝ} (hw : 1<w) :
    HeavyJump.wins m s w ↔
      ∃ t k, k+1=s ∧ (canonical t k).leaves=m+1 ∧
        ∀ u : Tree, u.leaves=m+1 → (canonical t k).J w ≤ u.J w := by
  let a : Weight := ⟨w,zero_lt_one.trans hw⟩
  have lc : 0<log 2 := log_pos (by norm_num)
  have sc (t k : ℕ) : log 2 * (canonical t k).J w = HeavyJump.broomScore (t+(k+1)) (k+1) w :=
    canonical_score a t k
  constructor
  · intro win
    obtain ⟨z,hz,hb,zb⟩ := global_minimum_exists hw (m+1) (by omega)
    obtain ⟨t,k,rfl⟩ := deep_is_canonical z (hz.symm ▸ (by omega : 2≤m+1)) hb
    rw [canonical_size] at hz
    have eq : t+(k+1)=m := by omega
    have eqs : s-1+1=s := by omega
    have eqm : m-s+(s-1+1)=m := by omega
    refine ⟨m-s,s-1,eqs,by rw [canonical_size]; omega,?_⟩
    intro u hu
    apply le_trans _ (zb u hu)
    apply (mul_le_mul_left lc).mp
    rw [sc,sc,eq,eqm,eqs]
    exact win.2.2 (k+1) (by omega) (by omega)
  · rintro ⟨t,k,hk,hn,hb⟩
    rw [canonical_size] at hn
    have eq : t+(k+1)=m := by omega
    refine ⟨hs,hm,?_⟩
    intro j hj hjm
    have zz := mul_le_mul_of_nonneg_left (hb (canonical (m-j) (j-1)) (by rw [canonical_size]; omega)) lc.le
    have eqs : j-1+1=j := by omega
    have eqm : m-j+(j-1+1)=m := by omega
    rw [sc,sc,eq,eqm,hk,eqs] at zz
    exact zz
end
end WeightedBroom.Marked
