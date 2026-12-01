import ExtensionLeafMerge
import Mathlib.Data.Multiset.Replicate

/-! E01. Exact finite search with the normalized integer S / blockMass.
The largest such integer represents the lightest current block. -/
namespace ExtensionExtrema.MergeSearch
open Multiset

/-- Contract k identical codes k*q to their parent q. Both are positive.
The first argument is the final forest and the second is the starting forest. -/
inductive Runs (out : Multiset ℕ) : Multiset ℕ → Prop
  | done : Runs out out
  | cut {k q : ℕ} {r : Multiset ℕ} (hk : 2≤k) (hq : 0<q)
      (next : Runs out ({q}+r)) : Runs out (replicate k (k*q)+r)

def Solves (s : Multiset ℕ) := Runs {1} s

/-- The first merge in some successful run can always be taken at any
specified largest denominator, even with arbitrary repetitions. -/
theorem largest_first {s : Multiset ℕ} (hs : Solves s) (m : ℕ) (hm : m∈s)
    (largest : ∀ x∈s, x≤m) :
    s={1} ∨ ∃ k q r, 2≤k ∧ 0<q ∧ m=k*q ∧ s=replicate k m+r ∧ Solves ({q}+r) := by
  induction hs with
  | done => exact Or.inl rfl
  | @cut k q R hk hq hrun ih =>
    have old : k*q ∈ replicate k (k*q)+R := mem_add.mpr (.inl (mem_replicate.mpr ⟨by omega,rfl⟩))
    have le := largest _ old
    by_cases same : m=k*q
    · exact Or.inr ⟨k,q,R,hk,hq,same,by rw [same],hrun⟩
    have lt : k*q<m := lt_of_le_of_ne le (Ne.symm same)
    have qlt : q<m := by nlinarith
    have hmR : m∈R := (mem_add.mp hm).resolve_left (fun he => same (eq_of_mem_replicate he))
    have hbig (x : ℕ) (hx : x∈({q}+R : Multiset ℕ)) : x≤m := by
      rcases mem_add.mp hx with h | h
      · rw [mem_singleton.mp h]; exact qlt.le
      · exact largest _ (mem_add.mpr (.inr h))
    rcases ih (mem_add.mpr (.inr hmR)) hbig with endOne | ⟨j,p,R',hj,hp,mp,split,after⟩
    · have card := congrArg Multiset.card endOne
      simp only [Multiset.card_add,card_singleton] at card
      have := card_pos.mpr (by intro e; simp [e] at hmR : R≠0)
      omega
    · have ct := congrArg (count m) split
      simp only [count_add,count_replicate_self,count_singleton,if_neg qlt.ne,if_neg qlt.ne',zero_add] at ct
      have sub : replicate j m≤R := le_count_iff_replicate_le.mp (by omega)
      obtain ⟨S,hs⟩ := Multiset.le_iff_exists_add.mp sub
      have hR' : R'={q}+S := by
        apply add_left_cancel (a:=replicate j m)
        rw [←split,hs]; abel
      refine Or.inr ⟨j,p,replicate k (k*q)+S,hj,hp,mp,by rw [hs]; abel,?_⟩
      change Runs {1} _
      have next : Runs {1} ({q}+({p}+S)) := by
        rw [hR'] at after
        convert after using 1
        abel
      have first := Runs.cut hk hq next
      convert first using 1
      abel

/-- Possible first arities for the unique largest code. -/
def largestCode (s : Multiset ℕ) := s.toFinset.sup id
def choices (s : Multiset ℕ) : Finset ℕ :=
  (Finset.Icc 2 (count (largestCode s) s)).filter (fun k => k ∣ largestCode s ∧ 0<largestCode s)

def reduce (s : Multiset ℕ) (k : ℕ) :=
  {largestCode s / k} + (s-replicate k (largestCode s))

private theorem largest_mem {s : Multiset ℕ} (hn : s≠0) : largestCode s∈s := by
  have hne : s.toFinset.Nonempty := by simpa using hn
  obtain ⟨m,hm,hmax⟩ := s.toFinset.exists_max_image id hne
  have e : largestCode s=m := le_antisymm (Finset.sup_le (fun z hz => hmax z hz)) (Finset.le_sup (f:=id) hm)
  exact e ▸ mem_toFinset.mp hm

private theorem largest_le (s : Multiset ℕ) (x : ℕ) (hx : x∈s) : x≤largestCode s :=
  Finset.le_sup (f:=id) (mem_toFinset.mpr hx)

private theorem choice_data {s : Multiset ℕ} {k : ℕ} (h : k∈choices s) :
    2≤k ∧ 0<largestCode s / k ∧ largestCode s=k*(largestCode s/k) ∧
      s=replicate k (largestCode s)+(s-replicate k (largestCode s)) := by
  obtain ⟨⟨lo,hi⟩,hd,hpos⟩ := (show (2≤k ∧ k≤count (largestCode s) s) ∧ k∣largestCode s ∧ 0<largestCode s by
    simpa [choices] using h)
  have he := Nat.mul_div_cancel' hd
  have hk' : 0<largestCode s/k := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at he
    omega
  exact ⟨lo,hk',he.symm,(add_tsub_cancel_of_le (le_count_iff_replicate_le.mp hi)).symm⟩

theorem reduces_card {s : Multiset ℕ} {k : ℕ} (h : k∈choices s) :
    (reduce s k).card+ (k-1)=s.card := by
  have H := choice_data h
  have C := congrArg Multiset.card H.2.2.2
  simp only [Multiset.card_add,card_replicate] at C
  simp only [reduce,Multiset.card_add,card_singleton]
  omega

theorem recurrence (s : Multiset ℕ) :
    Solves s ↔ s={1} ∨ ∃ k∈choices s, Solves (reduce s k) := by
  constructor
  · intro hs
    have hn : s≠0 := by
      cases hs with
      | done => simp
      | cut hk _ _ =>
        intro h
        have hh := congrArg Multiset.card h
        simp at hh; omega
    rcases largest_first hs (largestCode s) (largest_mem hn) (largest_le s) with h | ⟨k,q,r,hk,hq,eq,hsplit,after⟩
    · exact Or.inl h
    · have hi : k≤count (largestCode s) s := by
        apply le_count_iff_replicate_le.mpr
        exact Multiset.le_iff_exists_add.mpr ⟨r,hsplit⟩
      have hm : 0<largestCode s := by rw [eq]; positivity
      have div : largestCode s/k=q := by rw [eq,Nat.mul_div_cancel_left _ (by omega)]
      have rem : s-replicate k (largestCode s)=r := by
        conv_lhs => lhs; rw [hsplit]
        exact add_tsub_cancel_left _ _
      exact Or.inr ⟨k,by simpa [choices] using And.intro (And.intro hk hi) (And.intro ⟨q,eq⟩ hm),
        by simpa [reduce,div,rem] using after⟩
  · rintro (rfl | ⟨k,hk,rest⟩)
    · exact .done
    · have H := choice_data hk
      have h := Runs.cut H.1 H.2.1 rest
      change Runs {1} _ at h ⊢
      rw [←H.2.2.1,←H.2.2.2] at h
      exact h

/-- The ordinary integer search uses at most one branch per allowed arity. -/
def search : ℕ → Multiset ℕ → Bool
  | 0, _ => false
  | fuel+1, s => decide (s={1}) || decide (∃ k∈choices s, search fuel (reduce s k)=true)

theorem search_correct (fuel : ℕ) (s : Multiset ℕ) (hb : s.card≤fuel) :
    search fuel s=true ↔ Solves s := by
  induction fuel generalizing s with
  | zero =>
    have he : s=0 := card_eq_zero.mp (by omega)
    subst s
    rw [recurrence]
    simp [search,choices]
  | succ fuel ih =>
    rw [recurrence]
    simp only [search,Bool.or_eq_true,decide_eq_true_eq]
    apply or_congr_right
    constructor
    · rintro ⟨k,h,hk⟩
      have size := reduces_card h
      have lo := (choice_data h).1
      exact ⟨k,h,(ih _ (by omega)).mp hk⟩
    · rintro ⟨k,h,hk⟩
      have size := reduces_card h
      have lo := (choice_data h).1
      exact ⟨k,h,(ih _ (by omega)).mpr hk⟩

/-- Full search-tree size before any early success or memoization. -/
def nodes : ℕ → Multiset ℕ → ℕ
  | 0, _ => 0
  | fuel+1, s => 1+∑ k∈choices s,nodes fuel (reduce s k)

private theorem pow_sum (n : ℕ) : 1+∑ i∈Finset.range n, (2:ℕ)^i=2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega

theorem search_nodes_le (fuel : ℕ) (s : Multiset ℕ) : nodes fuel s≤2^(s.card-1) := by
  induction fuel generalizing s with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    let N := s.card
    have low (k : ℕ) (hk : k∈choices s) := (choice_data hk).1
    have high (k : ℕ) (hk : k∈choices s) : k≤N := by
      have hh := congrArg Multiset.card (choice_data hk).2.2.2
      simp only [card_add,card_replicate] at hh
      dsimp [N]; omega
    have inj : Set.InjOn (fun k => N-k) (choices s) := by
      intro i hi j hj h
      have h1 := high _ hi; have h2 := high _ hj
      dsimp only at h; omega
    have inside : (choices s).image (fun k => N-k) ⊆ Finset.range (N-1) := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      have h1 := high _ hk; have h2 := low _ hk
      exact Finset.mem_range.mpr (by omega)
    have bound (k : ℕ) (hk : k∈choices s) : nodes fuel (reduce s k)≤2^(N-k) := by
      have h1 := high _ hk; have h2 := low _ hk
      have size := reduces_card hk
      change (reduce s k).card+(k-1)=N at size
      exact (ih _).trans_eq (by congr 1; omega)
    calc
      _ ≤ 1+∑ k∈choices s,2^(N-k) := Nat.add_le_add_left (Finset.sum_le_sum bound) _
      _ = 1+∑ j∈(choices s).image (fun k => N-k),2^j := by rw [Finset.sum_image inj]
      _ ≤ 1+∑ j∈Finset.range (N-1),2^j :=
        Nat.add_le_add_left (Finset.sum_le_sum_of_subset inside) _
      _ = _ := pow_sum _

open Exchange LeafMerge
open WeightedBroom (Weight)

private theorem Runs.trans {s t u : Multiset ℕ} (h : Runs t s) (g : Runs u t) : Runs u s := by
  induction h with
  | done => exact g
  | cut hk hq _ ih => exact .cut hk hq ih

private theorem Runs.frame {s t : Multiset ℕ} (h : Runs t s) (r : Multiset ℕ) : Runs (t+r) (s+r) := by
  induction h with
  | done => exact .done
  | cut hk hq _ ih => simpa only [add_assoc] using Runs.cut hk hq (by simpa only [add_assoc] using ih)

private theorem Runs.parallel {s t u v : Multiset ℕ} (h : Runs t s) (g : Runs v u) : Runs (t+v) (s+u) := by
  apply (h.frame u).trans
  simpa only [add_comm] using g.frame t

private theorem parallel_family {k : ℕ} {s t : Fin k → Multiset ℕ} (h : ∀ j, Runs (t j) (s j)) :
    Runs (∑ i,t i) (∑ i,s i) := by
  have a (L : Finset (Fin k)) : Runs (∑ i∈L,t i) (∑ i∈L,s i) := by
    induction L using Finset.induction_on with
    | empty => simp; exact .done
    | insert i L hi ih => simpa [Finset.sum_insert,hi] using (h i).parallel ih
  exact a Finset.univ

/-- Code at a leaf is its root-path product times the initial code q. -/
def codes (q : ℕ) : Tree → Multiset ℕ
  | .leaf _ => {q}
  | .branch k a b f => let p := (k+2)*q
                       codes p a+codes p b+∑ j,codes p (f j)

private theorem repeat_all {α : Type*} (x : α) (k : ℕ) :
    {x}+{x}+(∑ _ : Fin k,({x} : Multiset α))=replicate (k+2) x := by
  simp [Multiset.replicate_succ,Multiset.nsmul_singleton,add_assoc]

theorem codes_run (t : Tree) (q : ℕ) (hq : 0<q) : Runs {q} (codes q t) := by
  induction t generalizing q with
  | leaf w => exact .done
  | branch k a b f ia ib ih =>
    let p := (k+2)*q
    have hp : 0<p := Nat.mul_pos (by omega) hq
    have children := ((ia p hp).parallel (ib p hp)).parallel (parallel_family (fun j => ih j p hp))
    apply children.trans
    rw [repeat_all]
    exact (by simpa [p] using Runs.cut (k:=k+2) (r:=0) (by omega) hq (by simpa using (Runs.done (out:={q}))))

noncomputable def decoded (S : ℝ) (q : ℕ) := S/q

private theorem decoded_inj {S : ℝ} (h : 0<S) : Function.Injective (decoded S) := by
  intro i j eq
  unfold decoded at eq
  simp only [div_eq_mul_inv,mul_right_inj' h.ne',inv_inj,Nat.cast_inj] at eq
  exact eq

private theorem bag_map_sum {α β : Type*} (f : α → β) (a : Fin k → Multiset α) :
    (∑ i,a i).map f=∑ i,(a i).map f := by
  have z (L : Finset (Fin k)) : (∑ i∈L,a i).map f=∑ i∈L,(a i).map f := by
    induction L using Finset.induction_on with
    | empty => simp
    | insert i L hi ih => simp [hi,ih]
  exact z Finset.univ

theorem codes_inventory {S : ℝ} (t : Tree) {q : ℕ} (hq : 0<q)
    (h : Balanced t) (hm : t.mass=decoded S q) : (codes q t).map (decoded S)=t.leaves := by
  induction t generalizing q with
  | leaf w => simp [codes,Tree.leaves,←hm,Tree.mass]
  | branch k a b f ia ib ih =>
    obtain ⟨ab,ff,aa,bb,fs⟩ := h
    have hk : (k:ℝ)+2≠0 := by positivity
    have hqR : (q:ℝ)≠0 := by positivity
    let p := (k+2)*q
    have dp : decoded S q = ((k:ℝ)+2)*decoded S p := by
      simp [decoded,p]
      field_simp
      ring
    have ha : a.mass=decoded S p := by
      simp [Tree.mass,←ab,ff] at hm
      rw [dp] at hm
      apply (mul_right_inj' hk).mp
      linear_combination hm
    have hp : 0<p := by dsimp [p]; positivity
    simp only [codes,Tree.leaves,Multiset.map_add,bag_map_sum]
    exact congrArg₂ (·+·) (congrArg₂ (·+·) (ia hp aa ha) (ib hp bb (ab.symm.trans ha)))
      (Finset.sum_congr rfl (fun j _ => ih j hp (fs j) ((ff j).trans ha)))

/-- Replace one specified occurrence of a leaf by any balanced tree of
the same mass. The equation records exact inventory, including repeated masses. -/
private theorem graft (t : Tree) (bt : Balanced t) (v : Tree) (bv : Balanced v)
    (hv : v.mass∈t.leaves) :
    ∃ u : Tree, Balanced u ∧ u.mass=t.mass ∧ u.leaves+{v.mass}=t.leaves+v.leaves := by
  induction t with
  | leaf w =>
    have e := Multiset.mem_singleton.mp hv
    exact ⟨v,bv,e,by simp [Tree.leaves,e,add_comm]⟩
  | branch k a b f ia ib ih =>
    obtain ⟨ab,ff,aa,bb,fs⟩ := bt
    simp only [Tree.leaves,mem_add,Finset.mem_sum] at hv
    rcases hv with (h|h)|⟨i,_,h⟩
    · obtain ⟨u,bu,mu,lu⟩ := ia aa h
      refine ⟨.branch k u b f,⟨mu.trans ab,fun i => (ff i).trans mu.symm,bu,bb,fs⟩,?_,?_⟩
      · simp [Tree.mass,mu]
      · simp only [Tree.leaves]
        calc
          _ = (u.leaves+{v.mass})+(b.leaves+∑ j,(f j).leaves) := by abel
          _ = _ := by rw [lu]; abel
    · obtain ⟨u,bu,mu,lu⟩ := ib bb h
      refine ⟨.branch k a u f,⟨ab.trans mu.symm,ff,aa,bu,fs⟩,?_,?_⟩
      · simp [Tree.mass,mu]
      · simp only [Tree.leaves]
        calc
          _ = (u.leaves+{v.mass})+(a.leaves+∑ j,(f j).leaves) := by abel
          _ = _ := by rw [lu]; abel
    · obtain ⟨u,bu,mu,lu⟩ := ih i (fs i) h
      let g := Function.update f i u
      have gm (j : Fin k) : (g j).mass=(f j).mass := by
        by_cases e : j=i
        · subst j; simpa [g] using mu
        · simp [g,Function.update_of_ne e]
      have gb (j : Fin k) : Balanced (g j) := by
        by_cases e : j=i
        · subst j; simpa [g] using bu
        · simpa [g,Function.update_of_ne e] using fs j
      refine ⟨.branch k a b g,⟨ab,fun j => (gm j).trans (ff j),aa,bb,gb⟩,?_,?_⟩
      · simp [Tree.mass,gm]
      · have off : (∑ j ∈ Finset.univ.erase i,(g j).leaves) = ∑ j ∈ Finset.univ.erase i,(f j).leaves := by
          apply Finset.sum_congr rfl
          intro j hj; simp [g,Function.update_of_ne (Finset.mem_erase.mp hj).1]
        simp only [Tree.leaves]
        rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        rw [←Finset.sum_erase_add Finset.univ (fun j => (f j).leaves) (Finset.mem_univ i),off]
        simp only [g,Function.update_self]
        calc
          _ = (a.leaves+b.leaves+∑ j∈Finset.univ.erase i,(f j).leaves)+(u.leaves+{v.mass}) := by abel
          _ = _ := by rw [lu]; abel

private def uniform (k : ℕ) (w : Weight) : Tree :=
  .branch k (.leaf w) (.leaf w) (fun _ => .leaf w)

private theorem uniform_spec (k : ℕ) (w : Weight) :
    Balanced (uniform k w) ∧ (uniform k w).mass=((k:ℝ)+2)*w.val ∧
      (uniform k w).leaves=replicate (k+2) w.val := by
  refine ⟨⟨rfl,fun _ => rfl,trivial,trivial,fun _ => trivial⟩,?_,?_⟩
  · simp [uniform,Tree.mass]; ring
  · simpa only [uniform,Tree.leaves] using repeat_all w.val k

theorem realizes {S : ℝ} (hS : 0<S) {s : Multiset ℕ} (hr : Solves s) :
    ∃ t : Tree, Balanced t ∧ t.mass=S ∧ t.leaves=s.map (decoded S) := by
  induction hr with
  | done =>
    exact ⟨.leaf ⟨S,hS⟩,trivial,rfl,by simp [decoded,Tree.leaves]⟩
  | @cut k q r hk hq _ ih =>
    obtain ⟨t,bt,tm,tl⟩ := ih
    obtain ⟨d,rfl⟩ : ∃ d,k=d+2 := ⟨k-2,by omega⟩
    have hprod : 0<(d+2)*q := Nat.mul_pos (by omega) hq
    let w : Weight := ⟨decoded S ((d+2)*q),div_pos hS (by exact_mod_cast hprod)⟩
    obtain ⟨bv,vm,vl⟩ := uniform_spec d w
    have mv : (uniform d w).mass=decoded S q := by
      rw [vm]
      dsimp [w,decoded]
      push_cast
      field_simp
      ring
    have hv : (uniform d w).mass ∈ t.leaves := by rw [mv,tl]; simp
    obtain ⟨u,bu,um,ul⟩ := graft t bt _ bv hv
    refine ⟨u,bu,um.trans tm,?_⟩
    apply add_right_cancel (b:={decoded S q})
    rw [mv,tl,vl] at ul
    simp only [Multiset.map_add,Multiset.map_singleton,Multiset.map_replicate] at ul ⊢
    rw [ul]
    change {decoded S q}+_+replicate (d+2) (decoded S ((d+2)*q))=_
    abel

/-- On at least two input leaves the positive-code search decides existence
of a true full-score tree with the requested leaf weights and total mass. -/
theorem search_iff_full_score (S : ℝ) (hS : 0<S) (s : Multiset ℕ) (hs : 2≤s.card) :
    search s.card s=true ↔ ∃ t : Tree, t.mass=S ∧ t.leaves=s.map (decoded S) ∧ t.score=1 := by
  rw [search_correct _ _ le_rfl]
  constructor
  · intro solved
    obtain ⟨t,bt,hm,he⟩ := realizes hS solved
    refine ⟨t,hm,he,?_⟩
    cases t with
    | leaf w =>
      have n := congrArg Multiset.card he
      simp [Tree.leaves] at n; omega
    | branch k a b f => exact (LeafMerge.full_score_iff _ _ _ _).mpr bt
  · rintro ⟨t,hm,he,full⟩
    have bt : Balanced t := by
      cases t with
      | leaf => trivial
      | branch => exact (LeafMerge.full_score_iff _ _ _ _).mp full
    have eq := codes_inventory (S:=S) t (q:=1) (by decide) bt (by simpa [decoded] using hm)
    have same := Multiset.map_injective (decoded_inj hS) (eq.trans he)
    rw [←same]
    exact codes_run _ _ (by decide)

end ExtensionExtrema.MergeSearch
