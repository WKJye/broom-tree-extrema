import ExtensionExtremaBroom
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Binary coding and the low-entropy sufficient condition for unrestricted
maximizers in E01. Blocks may themselves contain subtrees. -/
noncomputable section
namespace ExtensionExtrema.Huffman
open Real WeightedBroom ExtensionExtrema.Exchange ExtensionExtrema.Exchange.Tree

private def pot (x : ℝ) := h x/log 2
private def bias (t : Tree) := t.num - pot t.mass

/-- Join two weighted subtrees under a new binary root. -/
def pair (a b : Tree) := Tree.branch 0 a b Fin.elim0

private theorem pair_mass (a b : Tree) : (pair a b).mass=a.mass+b.mass := by simp [pair,Tree.mass]
private theorem pair_leaves (a b : Tree) : (pair a b).leaves=a.leaves+b.leaves := by simp [pair,Tree.leaves]
private theorem pair_den (a b : Tree) : (pair a b).den=a.den+b.den+a.mass+b.mass := by
  simp [pair,Tree.den,Tree.mass]; ring
private theorem pair_bias (a b : Tree) : bias (pair a b)=bias a+bias b := by
  unfold bias pot
  simp only [pair_mass]
  simp [pair,Tree.num,Tree.mass,div_eq_mul_inv]; ring

/-- A requested upper bound on how many binary edges are added to an existing block. -/
private structure Slot where
  t : Tree
  depth : ℕ

private def cap (D : ℕ) (s : Slot) := 2^(D-s.depth)
private def bill (s : Slot) := s.t.den+s.t.mass*s.depth

private def realizes (l : List Slot) (t : Tree) :=
  t.mass = (l.map (fun s => s.t.mass)).sum ∧
  t.leaves = (l.map (fun s => s.t.leaves)).sum ∧
  bias t = (l.map (fun s => bias s.t)).sum ∧ t.den ≤ (l.map bill).sum

private theorem realizes_perm {l v : List Slot} (p : l.Perm v) (t : Tree) :
    realizes l t ↔ realizes v t := by
  unfold realizes
  simp only [(p.map _).sum_eq]

private theorem pop_deepest (l : List Slot) (hl : l≠[]) :
    ∃ a : Slot, ∃ R, l.Perm (a::R) ∧ ∀ x ∈ l, x.depth ≤ a.depth := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases he : l=[]
    · subst l; exact ⟨a,[],.refl _,by simp⟩
    · obtain ⟨b,R,p,hb⟩ := ih he
      rcases le_total a.depth b.depth with hh | hh
      · exact ⟨b,a::R,(p.cons a).trans (.swap ..),by simpa using And.intro hh hb⟩
      · exact ⟨a,l,.refl _,by simpa using (fun x hx => (hb x hx).trans hh : ∀ x ∈ l, x.depth ≤ a.depth)⟩

private theorem dvd_cap_sum {D m : ℕ} (l : List Slot) (hl : ∀ x ∈ l, x.depth ≤ m) :
    2^(D-m) ∣ (l.map (cap D)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    apply dvd_add
    · exact pow_dvd_pow 2 (by have h := hl a (by simp); omega : D-m ≤ D-a.depth)
    · exact ih (fun x hx => hl x (by simp [hx]))

private theorem merge_slots {D : ℕ} (a b : Slot) (L : List Slot) (ha : a.depth ≤ D)
    (hba : b.depth ≤ a.depth) (hL : ∀ x ∈ L, x.depth ≤ b.depth)
    (budget : ((a::b::L).map (cap D)).sum ≤ 2^D) :
    let c : Slot := ⟨pair a.t b.t,b.depth-1⟩
    ((c::L).map (cap D)).sum ≤ 2^D ∧ ∀ u : Tree, realizes (c::L) u → realizes (a::b::L) u := by
  simp only [List.map_cons,List.sum_cons] at budget
  have pa : 0 < cap D a := pow_pos (by decide) _
  have pb : 0 < cap D b := pow_pos (by decide) _
  have bigger : cap D b + (L.map (cap D)).sum < 2^D := by omega
  have hb0 : 0 < b.depth := by
    by_contra! hz
    have h := Nat.eq_zero_of_le_zero hz
    simp [cap,h] at bigger
  let unit := cap D b
  have du : unit ∣ 2^D := pow_dvd_pow 2 (Nat.sub_le _ _)
  have ds : unit ∣ (L.map (cap D)).sum := dvd_cap_sum L hL
  have dd := Nat.dvd_sub du (dvd_add (dvd_refl unit) ds)
  have ub := Nat.le_of_dvd (Nat.sub_pos_of_lt bigger) dd
  have exp : D-(b.depth-1) = D-b.depth+1 := by omega
  have twice : 2^(D-(b.depth-1))=unit*2 := by rw [exp,pow_succ]; rfl
  constructor
  · change 2^(D-(b.depth-1))+(L.map (cap D)).sum ≤ 2^D
    rw [twice]; omega
  · intro u hu
    rcases hu with ⟨hm,he,hn,hd⟩
    refine ⟨?_,?_,?_,?_⟩
    · simpa [pair_mass,add_assoc] using hm
    · simpa [pair_leaves,add_assoc] using he
    · simpa [pair_bias,add_assoc] using hn
    · apply hd.trans
      simp only [List.map_cons,List.sum_cons,bill,pair_den,pair_mass]
      rw [Nat.cast_sub (by omega : 1≤b.depth),Nat.cast_one]
      have hle : (b.depth:ℝ) ≤ a.depth := by exact_mod_cast hba
      nlinarith only [mul_le_mul_of_nonneg_left hle a.t.mass_pos.le]

/-- Kraft sufficiency in its constructive form needed here: start with block
depth budgets, construct a full binary joining tree, and preserve the entropy
potential. Integer capacity, binary merge and all local costs are explicit. -/
private theorem kraft_tree (D : ℕ) (l : List Slot) (hl : l ≠ [])
    (depths : ∀ x ∈ l, x.depth ≤ D) (budget : (l.map (cap D)).sum ≤ 2^D) :
    ∃ t : Tree, realizes l t := by
  obtain ⟨a,A,p,hmax⟩ := pop_deepest l hl
  have ha := depths a (p.mem_iff.mpr (by simp))
  by_cases hA : A=[]
  · subst A; refine ⟨a.t,(realizes_perm p _).mpr ?_⟩
    simp [realizes,bill,a.t.mass_pos.le, mul_nonneg a.t.mass_pos.le (Nat.cast_nonneg a.depth)]
  · obtain ⟨b,L,q,hnext⟩ := pop_deepest A hA
    have h := p.trans (q.cons a)
    have ba := hmax b (h.mem_iff.mpr (by simp))
    have nh := merge_slots a b L ha ba (fun x hx => hnext x (q.mem_iff.mpr (by simp [hx])))
      (by rw [←(h.map (cap D)).sum_eq]; exact budget)
    let c : Slot := ⟨pair a.t b.t,b.depth-1⟩
    have nd : ∀ x ∈ c::L, x.depth ≤ D := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · dsimp [c]; omega
      · exact depths x (h.mem_iff.mpr (by simp [hx]))
    obtain ⟨u,hu⟩ := kraft_tree D (c::L) (by simp) nd nh.1
    exact ⟨u,(realizes_perm h _).mpr (nh.2 u hu)⟩
termination_by l.length
decreasing_by have hlen := h.length_eq; simp at hlen ⊢; omega

private def information (S x : ℝ) := log (S/x)/log 2
private def shannon (S : ℝ) (t : Tree) : Slot := ⟨t,⌈information S t.mass⌉₊⟩

private theorem mass_member (l : List Tree) (t : Tree) (ht : t ∈ l) :
    t.mass ≤ (masses l).sum := by
  have hn (L : List Tree) : 0 ≤ (masses L).sum := by
    induction L with
    | nil => exact le_rfl
    | cons a l ih => exact add_nonneg a.mass_pos.le ih
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_add_of_nonneg_right (hn l)
    · exact (ih h).trans (le_add_of_nonneg_left a.mass_pos.le)

private theorem budget_atom {S : ℝ} (hS : 0<S) (t : Tree) {D : ℕ}
    (hd : (shannon S t).depth ≤ D) :
    (cap D (shannon S t) : ℝ)*S ≤ (2:ℝ)^D*t.mass := by
  let n := (shannon S t).depth
  have h := Nat.le_ceil (information S t.mass)
  change information S t.mass ≤ (n:ℝ) at h
  have hlog := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp h
  have cmp : S/t.mass ≤ (2:ℝ)^n := by
    apply (log_le_log_iff (div_pos hS t.mass_pos) (by positivity)).mp
    simpa only [log_pow] using hlog
  have prod := (div_le_iff₀ t.mass_pos).mp cmp
  change ((2^(D-n) : ℕ) : ℝ)*S ≤ _
  push_cast
  have factor : (2:ℝ)^(D-n)*2^n = 2^D := by rw [←pow_add,Nat.sub_add_cancel hd]
  calc
    _ ≤ (2:ℝ)^(D-n) * ((2:ℝ)^n*t.mass) := mul_le_mul_of_nonneg_left prod (by positivity)
    _ = _ := by rw [←mul_assoc,factor]

private theorem scaled_budget {S : ℝ} (hS : 0<S) (D : ℕ) (l : List Tree)
    (hd : ∀ t ∈ l, (shannon S t).depth ≤ D) :
    ((((l.map (shannon S)).map (cap D)).sum : ℕ):ℝ)*S ≤ (2:ℝ)^D*(masses l).sum := by
  induction l with
  | nil => simp [masses]
  | cons a l ih =>
    have ha := budget_atom hS a (hd a (by simp))
    have hl := ih (fun t ht => hd t (by simp [ht]))
    simp only [masses,List.map_cons,List.sum_cons,Nat.cast_add,add_mul,mul_add]
    exact add_le_add ha hl

private def ideal (S : ℝ) (t : Tree) := t.den+t.mass*(information S t.mass+1)

private theorem strict_atom {S : ℝ} (t : Tree) (ht : t.mass ≤ S) :
    bill (shannon S t) < ideal S t := by
  have pos : 0 ≤ information S t.mass :=
    div_nonneg (log_nonneg ((one_le_div t.mass_pos).mpr ht)) (log_pos (by norm_num : (1:ℝ)<2)).le
  exact add_lt_add_left (mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one pos) t.mass_pos) _

private theorem bill_sum {S : ℝ} (l : List Tree) (hl : l ≠ []) (h : ∀ t ∈ l, t.mass≤S) :
    ((l.map (shannon S)).map bill).sum < (l.map (ideal S)).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have ha := strict_atom a (h a (by simp))
    by_cases he : l=[]
    · subst l; simpa using ha
    · exact add_lt_add ha (ih he (fun t ht => h t (by simp [ht])))

private theorem ideal_sum {S : ℝ} (hS : 0<S) (l : List Tree) :
    (l.map (ideal S)).sum =
    (l.map Tree.den).sum + (masses l).sum +
      ((masses l).sum*log S - ((masses l).map h).sum)/log 2 := by
  induction l with
  | nil => simp [masses]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,masses,ideal,information,
      log_div hS.ne' a.mass_pos.ne',div_eq_mul_inv,h,log_mul hS.ne' (inv_ne_zero a.mass_pos.ne'),log_inv]
    ring

private theorem binary_refinement (l : List Tree) (hl : l≠[]) :
    ∃ t : Tree, t.mass = (masses l).sum ∧ t.leaves = (l.map Tree.leaves).sum ∧
      t.num = (l.map Tree.num).sum + Chord.entropy (masses l)/log 2 ∧
      t.den < (l.map Tree.den).sum + (masses l).sum + Chord.entropy (masses l)/log 2 := by
  classical
  let S := (masses l).sum
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil l hl
  have hS : 0<S := a.mass_pos.trans_le (mass_member _ _ ha)
  let slots := l.map (shannon S)
  let D := slots.toFinset.sup Slot.depth
  have dep (s : Slot) (hs : s∈slots) : s.depth≤D := Finset.le_sup (List.mem_toFinset.mpr hs)
  have bound := scaled_budget hS D l (fun t ht => dep _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
  change ((((slots.map (cap D)).sum : ℕ):ℝ)*S) ≤ (2:ℝ)^D*S at bound
  have bn : (slots.map (cap D)).sum ≤ 2^D := by exact_mod_cast (mul_le_mul_right hS).mp bound
  obtain ⟨t,hm,he,hbias,hd⟩ := kraft_tree D slots (by simpa [slots] using hl) dep bn
  simp only [slots,List.map_map,Function.comp_def,shannon] at hm he hbias
  have id (l : List Tree) : (l.map bias).sum =
      (l.map Tree.num).sum - ((masses l).map h).sum/log 2 := by
    induction l with
    | nil => simp [masses]
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih,masses,bias,pot,div_eq_mul_inv]; ring
  change bias t=(l.map bias).sum at hbias
  rw [id] at hbias
  unfold bias at hbias
  change t.mass=S at hm
  have bnd := hd.trans_lt (bill_sum l hl (fun t ht => mass_member _ _ ht))
  rw [ideal_sum hS] at bnd
  refine ⟨t,hm,he,?_,bnd⟩
  unfold Chord.entropy
  change t.num - h t.mass/log 2 = _ at hbias
  rw [hm] at hbias
  dsimp only [S] at *
  linear_combination hbias

/-- The numerator of any fully binary tree on the same leaf masses. -/
def binaryNumerator (t : Tree) := pot t.mass - (t.leaves.map pot).sum

/-- Binary Shannon entropy of the normalized leaf weights. -/
def leafEntropy (t : Tree) := binaryNumerator t / t.mass

def IsBinary : Tree → Prop
  | .leaf _ => True
  | .branch k a b f => k=0 ∧ IsBinary a ∧ IsBinary b ∧ ∀ i, IsBinary (f i)

private theorem map_sum_multisets (f : Fin k → Multiset ℝ) (g : ℝ → ℝ) :
    ((∑ i, f i).map g).sum = ∑ i, ((f i).map g).sum := by
  have h (s : Finset (Fin k)) :
      ((∑ i ∈ s, f i).map g).sum = ∑ i ∈ s, ((f i).map g).sum := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert,hj,ih]
  exact h Finset.univ

theorem mass_eq_weights (t : Tree) : t.mass = t.leaves.sum := by
  induction t with
  | leaf w => simp [Tree.mass,Tree.leaves]
  | branch k a b f ha hb hf =>
    have h := map_sum_multisets (fun i => (f i).leaves) id
    simp only [Multiset.map_id] at h
    simp [Tree.leaves,Tree.mass,ha,hb,hf,h]

private theorem cap_branch (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    binaryNumerator (.branch k a b f) =
      (h (Tree.branch k a b f).mass-h a.mass-h b.mass-∑ i,h (f i).mass)/log 2 +
      binaryNumerator a + binaryNumerator b + ∑ i, binaryNumerator (f i) := by
  simp only [binaryNumerator, pot,Tree.leaves,Multiset.map_add,Multiset.sum_add,
    map_sum_multisets,Finset.sum_sub_distrib,←Finset.sum_div]
  ring

private theorem local_nonneg (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    0 ≤ h (Tree.branch k a b f).mass-h a.mass-h b.mass-∑ i,h (f i).mass := by
  let l : List Weight := List.ofFn fun i => (⟨(f i).mass,(f i).mass_pos⟩ : Weight)
  have e := ent_nonneg ((⟨a.mass,a.mass_pos⟩ : Weight)::⟨b.mass,b.mass_pos⟩::l)
  simp only [ent,mass_cons,leavesH_cons,WeightedBroom.mass,leavesH,l,List.map_ofFn,Function.comp_def,
    Fin.sum_ofFn,List.map_cons,List.sum_cons] at e
  change 0 ≤ h (a.mass+b.mass+_)-h a.mass-h b.mass-_
  rw [add_assoc]
  linarith

theorem numerator_upper (t : Tree) : t.num ≤ binaryNumerator t := by
  induction t with
  | leaf w => simp [Tree.num,binaryNumerator,Tree.mass,Tree.leaves]
  | branch k a b f ha hb hf =>
    rw [cap_branch]
    simp only [Tree.num]
    apply add_le_add _ (Finset.sum_le_sum fun i _ => hf i)
    apply add_le_add _ hb
    apply add_le_add _ ha
    exact div_le_div_of_nonneg_left (local_nonneg k a b f) (log_pos (by norm_num : (1:ℝ)<2))
      (log_le_log (by norm_num : (0:ℝ)<2) (by linarith [Nat.cast_nonneg (α:=ℝ) k]))

theorem numerator_binary {t : Tree} (ht : IsBinary t) : t.num = binaryNumerator t := by
  induction t with
  | leaf w => simp [Tree.num,binaryNumerator,Tree.mass,Tree.leaves]
  | branch k a b f ha hb hf =>
    obtain ⟨rfl,hab,hbb,_⟩ := ht
    simp [Tree.num,cap_branch,ha hab,hb hbb]

theorem score_le_entropy (t : Tree) : t.score ≤ leafEntropy t := by
  cases t with
  | leaf w => simp [Tree.score,leafEntropy,binaryNumerator,Tree.den,Tree.num,Tree.mass,Tree.leaves]
  | branch k a b f =>
    let t := Tree.branch k a b f
    have hcap := numerator_upper t
    have hden : t.mass ≤ t.den := by
      change _ ≤ t.mass+a.den+b.den+_
      linarith [a.den_nonneg,b.den_nonneg,Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (f i).den_nonneg)]
    exact (div_le_div_of_nonneg_left t.num_nonneg t.mass_pos hden).trans
      (div_le_div_of_nonneg_right hcap t.mass_pos.le)

/-- The replacement keeps all leaves and strictly raises the fixed-parameter objective. -/
def sameHigher (r : ℝ) (u t : Tree) :=
  u.mass = t.mass ∧ u.leaves=t.leaves ∧ cost r t < cost r u

private theorem join_children (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    join (children (Tree.branch k a b f)) = .branch k a b f := by
  have e : (⟨(List.ofFn f).length,(List.ofFn f).get⟩ : Σ n, Fin n → Tree) = ⟨k,f⟩ :=
    Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i => List.get_ofFn f i)
  exact congrArg (fun v : Σ n, Fin n → Tree => Tree.branch v.1 a b v.2) e

private theorem sum_cost (r : ℝ) (l : List Tree) : (l.map (cost r)).sum =
    (l.map Tree.num).sum-r*(l.map Tree.den).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,cost]; ring

/-- A multifurcation of any arity at least three can be strictly improved at
any fixed positive whole-tree parameter below the low-entropy threshold. -/
theorem improve_branch {r : ℝ} (hr : 0<r) (hcut : r ≤ 1-log 2/log 3)
    (l : List Tree) (hd : 3 ≤ l.length) : ∃ u : Tree, sameHigher r u (join l) := by
  have hn : l ≠ [] := fun he => by simp [he] at hd
  obtain ⟨u,hm,he,ha,hb⟩ := binary_refinement l hn
  have h2 : 2 ≤ l.length := by omega
  have hx : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hy : 0 < log (3:ℝ) := log_pos (by norm_num)
  have ar : (3:ℝ) ≤ l.length := by exact_mod_cast hd
  have hlog := log_le_log (by norm_num : (0:ℝ)<3) ar
  have hl := hy.trans_le hlog
  have hα : r ≤ 1 - log 2/log l.length := by
    have le := div_le_div_of_nonneg_left hx.le hy hlog
    linarith
  let E := Chord.entropy (masses l)/log 2
  have epos : 0 ≤ E := by
    let w := l.map fun t => (⟨t.mass,t.mass_pos⟩ : Weight)
    have ee := ent_nonneg w
    simpa [E,Chord.entropy,masses,ent,leavesH,WeightedBroom.mass,w,List.map_map,Function.comp_def]
      using div_nonneg ee hx.le
  have ident : Chord.invLog l.length * Chord.entropy (masses l) = (log 2/log l.length)*E := by
    dsimp [Chord.invLog,E]
    field_simp
    ring
  have bound := mul_le_mul_of_nonneg_right hα epos
  change u.den < (l.map Tree.den).sum+(masses l).sum+E at hb
  change u.num = (l.map Tree.num).sum+E at ha
  have d := mul_lt_mul_of_pos_left hb hr
  refine ⟨u,hm.trans (mass_join l h2).symm, he.trans (leaves_join l h2).symm,?_⟩
  rw [cost_join _ _ h2,ident,sum_cost,cost,ha]
  nlinarith only [d,bound]

private theorem improve_nonbinary {r : ℝ} (hr : 0<r) (hc : r ≤ 1-log 2/log 3)
    (t : Tree) (hn : ¬ IsBinary t) : ∃ u : Tree, sameHigher r u t := by
  classical
  induction t with
  | leaf w => exact (hn trivial).elim
  | branch k a b f ia ib _ =>
    cases k with
    | succ k =>
      have hd : 3 ≤ (children (Tree.branch (k+1) a b f)).length := by simp [children]
      have h := improve_branch hr hc _ hd
      rw [join_children] at h; exact h
    | zero =>
      have n : ¬ IsBinary a ∨ ¬ IsBinary b := by
        by_contra! h
        exact hn ⟨rfl,h.1,h.2,fun i => Fin.elim0 i⟩
      rcases n with n | n
      · obtain ⟨u,hm,he,hc⟩ := ia n
        refine ⟨Tree.branch 0 u b f,by simp only [Tree.mass,hm],by simp only [Tree.leaves,he],?_⟩
        unfold cost at hc ⊢
        simp only [Tree.num,Tree.den,Tree.mass,hm]
        linear_combination hc
      · obtain ⟨u,hm,he,hc⟩ := ib n
        refine ⟨Tree.branch 0 a u f,by simp only [Tree.mass,hm],by simp only [Tree.leaves,he],?_⟩
        unfold cost at hc ⊢
        simp only [Tree.num,Tree.den,Tree.mass,hm]
        linear_combination hc

theorem entropy_eq_of_leaves {u t : Tree} (he : u.leaves=t.leaves) :
    leafEntropy u=leafEntropy t := by
  simp only [leafEntropy,binaryNumerator,mass_eq_weights,he]

private theorem score_mul_den (t : Tree) : t.score*t.den=t.num := by
  cases t with
  | leaf w => simp [Tree.score,Tree.num,Tree.den]
  | branch k a b f => exact div_mul_cancel₀ _ (branch_den_pos k a b f).ne'

/-- A true maximizer has only binary internal vertices, even at the threshold. -/
theorem every_maximum_is_binary (t : Tree) (low : leafEntropy t ≤ 1-log 2/log 3)
    (win : ∀ u : Tree, u.leaves=t.leaves → u.score≤t.score) : IsBinary t := by
  by_contra hn
  have pos : 0<t.score := by
    cases t with
    | leaf w => exact (hn trivial).elim
    | branch k a b f => exact div_pos (branch_num_pos k a b f) (branch_den_pos k a b f)
  obtain ⟨u,_,he,hgain⟩ := improve_nonbinary pos ((score_le_entropy t).trans low) t hn
  have hu := mul_le_mul_of_nonneg_right (win u he) u.den_nonneg
  rw [score_mul_den] at hu
  unfold cost at hgain
  rw [score_mul_den] at hgain
  linarith

private theorem binary_score_iff_depth {u t : Tree} (he : u.leaves=t.leaves)
    (hu : IsBinary u) (ht : IsBinary t) : u.score≤t.score ↔ t.den≤u.den := by
  have n : u.num=t.num := by
    simp only [numerator_binary hu,numerator_binary ht,binaryNumerator,mass_eq_weights,he]
  cases t with
  | leaf w =>
    cases u with
    | leaf v => simp [Tree.score,Tree.num,Tree.den]
    | branch k a b f => exact ((branch_num_pos k a b f).ne' n).elim
  | branch k a b f =>
    cases u with
    | leaf w => exact ((branch_num_pos k a b f).ne' n.symm).elim
    | branch j s v g =>
      unfold Tree.score
      rw [n,div_le_div_iff₀ (branch_den_pos j s v g) (branch_den_pos k a b f)]
      exact mul_le_mul_left (branch_num_pos k a b f)

/-- With positive leaf weights below the entropy threshold, the global
maximizers are precisely the binary trees of minimum weighted leaf depth. -/
theorem maximum_iff_minimum_binary_depth (t : Tree) (low : leafEntropy t ≤ 1-log 2/log 3) :
    (∀ u : Tree, u.leaves=t.leaves → u.score≤t.score) ↔
    IsBinary t ∧ ∀ b : Tree, b.leaves=t.leaves → IsBinary b → t.den≤b.den := by
  classical
  constructor
  · intro win
    have ht := every_maximum_is_binary t low win
    exact ⟨ht,fun b he hb => (binary_score_iff_depth he hb ht).mp (win b he)⟩
  · rintro ⟨ht,hdepth⟩ u he
    let s := (finite_fiber t).toFinset
    have mem (v : Tree) : v ∈ s ↔ v.leaves=t.leaves := by simp [s]
    obtain ⟨b,hb,hmax⟩ := s.exists_max_image Tree.score ⟨t,(mem t).mpr rfl⟩
    have be := (mem b).mp hb
    have bbin := every_maximum_is_binary b ((entropy_eq_of_leaves be).trans_le low)
      (fun v hv => hmax v ((mem v).mpr (hv.trans be)))
    exact (hmax u ((mem u).mpr he)).trans ((binary_score_iff_depth be bbin ht).mpr (hdepth b be bbin))

/-- The binary Huffman merge rule, allowing any tie-breaking between equal weights. -/
inductive Greedy : List Tree → Tree → Prop
  | single (t : Tree) : Greedy [t] t
  | merge {l R : List Tree} {a b t : Tree} (p : l.Perm (a::b::R))
      (hab : a.mass≤b.mass) (small : ∀ z ∈ R, b.mass≤z.mass)
      (next : Greedy (pair a b::R) t) : Greedy l t

private theorem smallest_deepest (D : ℕ) (l : List Slot) (a : Tree)
    (hm : a∈l.map Slot.t) (hmin : ∀ x ∈ l, a.mass ≤ x.t.mass)
    (hbound : ∀ x ∈ l, x.depth ≤ D) :
    ∃ (d : ℕ) (R : List Slot), (∃ v ∈ l, v.depth=d) ∧ d≤D ∧ (∀ x ∈ R, x.depth ≤ d) ∧
      (a :: R.map Slot.t).Perm (l.map Slot.t) ∧
      cap D ⟨a,d⟩ + (R.map (cap D)).sum = (l.map (cap D)).sum ∧
      bill ⟨a,d⟩ + (R.map bill).sum ≤ (l.map bill).sum := by
  classical
  have hn : l ≠ [] := fun h => by simp [h] at hm
  obtain ⟨b,L,p,hmax⟩ := pop_deepest l hn
  have hb := p.mem_iff.mpr (List.mem_cons_self ..)
  have hD := hbound b hb
  by_cases eq : b.t=a
  · refine ⟨b.depth,L,⟨b,hb,rfl⟩,hD,fun x hx => hmax x (p.mem_iff.mpr (by simp [hx])),?_,?_,?_⟩
    · simpa [eq] using (p.map Slot.t).symm
    · rw [(p.map (cap D)).sum_eq]; rfl
    · rw [(p.map bill).sum_eq,←eq]; exact le_rfl
  · have mem := (p.map Slot.t).mem_iff.mp hm
    simp only [List.map_cons,List.mem_cons] at mem
    obtain ⟨c,hc,ca⟩ := List.mem_map.mp (mem.resolve_left (Ne.symm eq))
    let Q := L.erase c
    have q : l.Perm (b::c::Q) := p.trans ((List.perm_cons_erase hc).cons b)
    have cb := hmax c (q.mem_iff.mpr (by simp))
    let x : Slot := ⟨b.t,c.depth⟩
    refine ⟨b.depth,x::Q,⟨b,hb,rfl⟩,hD,?_,?_,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact cb
      · exact hmax y (q.mem_iff.mpr (by simp [hy]))
    · simpa [x,ca] using ((List.Perm.swap b.t c.t (Q.map Slot.t)).trans (q.map Slot.t).symm)
    · rw [(q.map (cap D)).sum_eq]; rfl
    · rw [(q.map bill).sum_eq,←ca]
      have small := hmin b hb
      have hcd : (c.depth : ℝ) ≤ b.depth := by exact_mod_cast cb
      rw [←ca] at small
      simp only [List.map_cons,List.sum_cons,bill,x]
      nlinarith only [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr hcd)]

private theorem greedy_kraft {l : List Tree} {t : Tree} (g : Greedy l t) (D : ℕ)
    (s : List Slot) (p : (s.map Slot.t).Perm l) (hd : ∀ x∈s, x.depth≤D)
    (budget : (s.map (cap D)).sum≤2^D) : t.den ≤ (s.map bill).sum := by
  induction g generalizing s with
  | single t =>
    have h := p.length_eq
    cases s with
    | nil => simp at h
    | cons x xs =>
      have hx : xs=[] := by simpa using h
      subst xs
      have eq : x.t=t := by simpa using p
      simp [bill,eq,mul_nonneg t.mass_pos.le (Nat.cast_nonneg x.depth)]
  | @merge l R a b t q hab small next ih =>
    have perm := p.trans q
    have aSmall (x : Slot) (hx : x∈s) : a.mass≤x.t.mass := by
      have m := perm.mem_iff.mp (List.mem_map_of_mem hx)
      rcases List.mem_cons.mp m with e | m
      · rw [e]
      rcases List.mem_cons.mp m with e | m
      · rw [e]; exact hab
      · exact hab.trans (small _ m)
    obtain ⟨d,A,_,hdD,hA,pa,ca,ba⟩ := smallest_deepest D s a
      (perm.mem_iff.mpr (by simp)) aSmall hd
    have pA := (pa.trans perm).cons_inv
    have bSmall (x : Slot) (hx : x∈A) : b.mass≤x.t.mass := by
      have m := pA.mem_iff.mp (List.mem_map_of_mem hx)
      rcases List.mem_cons.mp m with e | m
      · rw [e]
      · exact small _ m
    obtain ⟨e,B,⟨v,hv,ve⟩,heD,hB,pb,cb,bb⟩ := smallest_deepest D A b
      (pA.mem_iff.mpr (by simp)) bSmall (fun x hx => (hA x hx).trans hdD)
    have ed : e≤d := by
      rw [←ve]; exact hA v hv
    let x : Slot := ⟨a,d⟩
    let y : Slot := ⟨b,e⟩
    have bu : ((x::y::B).map (cap D)).sum ≤ 2^D := by
      simpa only [List.map_cons,List.sum_cons,cb,ca,x,y] using budget
    have prev := merge_slots x y B hdD ed hB bu
    let z : Slot := ⟨pair a b,e-1⟩
    have dz (u : Slot) (hu : u∈z::B) : u.depth≤D := by
      rcases List.mem_cons.mp hu with rfl | hu
      · dsimp [z]; omega
      · exact (hB u hu).trans heD
    have tail := (pb.trans pA).cons_inv
    have rec := ih (z::B) (tail.cons _) dz prev.1
    apply rec.trans
    have epos : 0<e := by
      by_contra! hh
      have hz : e=0 := Nat.eq_zero_of_le_zero hh
      have px : 0<cap D x := pow_pos (by decide) _
      simp only [List.map_cons,List.sum_cons] at bu
      change cap D x+(2^(D-e)+_) ≤ 2^D at bu
      rw [hz,Nat.sub_zero] at bu
      omega
    have cast : (e:ℝ) ≤ d := by exact_mod_cast ed
    have reduced : bill z ≤ bill x+bill y := by
      simp only [z,x,y,bill,pair_den,pair_mass,Nat.cast_sub (by omega : 1 ≤ e),Nat.cast_one]
      nlinarith only [mul_le_mul_of_nonneg_left cast a.mass_pos.le]
    simp only [List.map_cons,List.sum_cons]
    change bill x+(A.map bill).sum ≤ _ at ba
    change bill y+(B.map bill).sum ≤ _ at bb
    linarith

private def fringe (d : ℕ) : Tree → List Slot
  | .leaf w => [⟨.leaf w,d⟩]
  | .branch _ a b _ => fringe (d+1) a ++ fringe (d+1) b

private def binaryHeight : Tree → ℕ
  | .leaf _ => 0
  | .branch _ a b _ => (max (binaryHeight a) (binaryHeight b))+1

private theorem fringe_bounds {t : Tree} (d D : ℕ) (hd : binaryHeight t+d ≤ D) :
    (∀ x∈fringe d t, x.depth ≤ D) ∧ ((fringe d t).map (cap D)).sum=2^(D-d) := by
  induction t generalizing d with
  | leaf w => simpa [fringe,cap] using (show d≤D by simpa [binaryHeight] using hd)
  | branch k a b f ha hb _ =>
    simp only [binaryHeight] at hd
    have ad : binaryHeight a+(d+1) ≤ D := by omega
    have bd : binaryHeight b+(d+1) ≤ D := by omega
    obtain ⟨aa,ab⟩ := ha (d+1) ad
    obtain ⟨ba,bb⟩ := hb (d+1) bd
    refine ⟨?_,?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (aa x) (ba x)
    · simp only [fringe,List.map_append,List.sum_append,ab,bb]
      have h : D-d=(D-(d+1))+1 := by omega
      rw [h,pow_succ]; omega

private def leafOf (x : ℝ) : Tree :=
  if hx : 0<x then .leaf ⟨x,hx⟩ else .leaf ⟨1,zero_lt_one⟩

private theorem fringe_properties {t : Tree} (ht : IsBinary t) (d : ℕ) :
    (((fringe d t).map Slot.t : List Tree) : Multiset Tree) = t.leaves.map leafOf ∧
    ((fringe d t).map bill).sum = t.den+t.mass*d := by
  induction t generalizing d with
  | leaf w => simp [fringe,Tree.leaves,leafOf,w.property,Tree.den,Tree.mass,bill]
  | branch k a b f ha hb _ =>
    obtain ⟨rfl,hab,hbb,_⟩ := ht
    obtain ⟨al,ad⟩ := ha hab (d+1)
    obtain ⟨bl,bd⟩ := hb hbb (d+1)
    constructor
    · simp only [fringe,List.map_append,←Multiset.coe_add,al,bl,Tree.leaves,Finset.sum_empty,Finset.univ_eq_empty,add_zero,Multiset.map_add]
    · simp [fringe,Tree.den,Tree.mass,ad,bd]; ring

private theorem greedy_invariants {l : List Tree} {u : Tree} (g : Greedy l u)
    (hb : ∀ v∈l, IsBinary v) : IsBinary u ∧ u.leaves=(l.map Tree.leaves).sum := by
  induction g with
  | single t => exact ⟨hb t (by simp), by simp⟩
  | @merge l R a b t p _ _ _ ih =>
    have h (v : Tree) (hv : v∈a::b::R) := hb v (p.mem_iff.mpr hv)
    have hpair : IsBinary (pair a b) := ⟨rfl,h a (by simp),h b (by simp),fun i => i.elim0⟩
    have rec := ih (fun v hv => by rcases List.mem_cons.mp hv with rfl | hm
                                   · exact hpair
                                   · exact h v (by simp [hm]))
    refine ⟨rec.1,?_⟩
    rw [rec.2,(p.map Tree.leaves).sum_eq]
    simp [pair_leaves,add_assoc]

/-- Every nonempty forest has a Huffman run, including forests with repeated weights. -/
theorem exists_greedy (l : List Tree) (hl : l≠[]) : ∃ u, Greedy l u := by
  classical
  have pick (xs : List Tree) (hn : xs≠[]) :
      ∃ a R, xs.Perm (a::R) ∧ ∀ z∈xs, a.mass≤z.mass := by
    obtain ⟨a,ha,hmin⟩ := xs.toFinset.exists_min_image Tree.mass (by simpa using hn)
    have mem := List.mem_toFinset.mp ha
    exact ⟨a,xs.erase a,List.perm_cons_erase mem,fun z hz => hmin z (List.mem_toFinset.mpr hz)⟩
  obtain ⟨a,A,pa,ha⟩ := pick l hl
  by_cases e : A=[]
  · subst A; rw [List.perm_singleton.mp pa]; exact ⟨a,.single a⟩
  · obtain ⟨b,R,pb,hb⟩ := pick A e
    have p := pa.trans (pb.cons a)
    obtain ⟨t,ht⟩ := exists_greedy (pair a b::R) (by simp)
    exact ⟨t,.merge p (ha b (p.mem_iff.mpr (by simp))) (fun z hz =>
      hb z (pb.mem_iff.mpr (by simp [hz]))) ht⟩
termination_by l.length
decreasing_by have h := p.length_eq; simp at h ⊢; omega

/-- Greedy merging minimizes the weighted leaf depth over every full binary
competitor with the same leaf multiset. The proof permits arbitrary ties. -/
theorem greedy_minimizes_depth {w : List Weight} {u : Tree} (g : Greedy (w.map Tree.leaf) u) :
    IsBinary u ∧ ∀ b : Tree, b.leaves=u.leaves → IsBinary b → u.den≤b.den := by
  have hu := greedy_invariants g (by
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    trivial)
  refine ⟨hu.1,?_⟩
  intro b be bin
  have hleaves : (u.leaves.map leafOf) = (w.map Tree.leaf : List Tree) := by
    rw [hu.2]
    clear hu g be bin b u
    induction w with
    | nil => simp
    | cons w l ih =>
      simp only [List.map_cons,List.sum_cons,Tree.leaves,Multiset.map_add,Multiset.map_singleton,ih]
      change {(if hx : 0 < w.val then Tree.leaf ⟨w.val,hx⟩ else _)} + _ = _
      rw [dif_pos w.property]
      rfl
  have pr := fringe_properties bin 0
  have perm : ((fringe 0 b).map Slot.t).Perm (w.map Tree.leaf) :=
    Multiset.coe_eq_coe.mp (pr.1.trans ((congrArg (Multiset.map leafOf) be).trans hleaves))
  obtain ⟨hd,hc⟩ := fringe_bounds (t:=b) 0 (binaryHeight b) (by omega)
  simpa only [pr.2,Nat.cast_zero,mul_zero,add_zero] using
    greedy_kraft g (binaryHeight b) (fringe 0 b) perm hd (by simpa using hc.le)

/-- Under the low-entropy hypothesis, every Huffman greedy run produces a
global maximizer even when multifurcating competitors are permitted. -/
theorem greedy_globally_maximizes {w : List Weight} {u : Tree} (g : Greedy (w.map Tree.leaf) u)
    (low : leafEntropy u ≤ 1-log 2/log 3) :
    ∀ t : Tree, t.leaves=u.leaves → t.score≤u.score :=
  (maximum_iff_minimum_binary_depth u low).mpr (greedy_minimizes_depth g)

end ExtensionExtrema.Huffman
