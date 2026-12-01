import PhaseLocal
import FirstTie
open HeavyJump Real Set
namespace BroomPhase

structure Row where
  m : ℕ
  before : ℕ
  after : ℕ
  p : ℕ
  q : ℕ
  a : ℕ
  b : ℕ
  deriving Repr
noncomputable def Row.left (r : Row) : ℝ := (r.p:ℝ)/r.q
noncomputable def Row.right (r : Row) : ℝ := (r.a:ℝ)/r.b
def localOK (m s p q : ℕ) : Bool := beats m s 1 p q && beats m s (s-1) p q &&
  (s==m || beats m s (s+1) p q)
def Row.ok (r : Row) : Bool := let ⟨m,s,t,p,q,a,b⟩ := r
  decide (0<q ∧ 0<b ∧ q≤p ∧ p*b<a*q ∧ 1≤t ∧ t<s ∧ s≤m) &&
  localOK m s p q &&
  (if t=1 then skipBeat m s p q && beats m 1 s a b else t+1==s && localOK m t a b)

lemma localOK_sound {m s p q : ℕ} (hs : 2≤s) (hm : s≤m) (hq : 0<q) (hp : q≤p)
    (h : localOK m s p q=true) : Strict m s ((p:ℝ)/q) := by
  simp only [localOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  apply score_local ((one_le_div (by exact_mod_cast hq)).mpr (by exact_mod_cast hp)) hs hm
  · exact beats_sound (by omega) hm (by omega) (by omega) hq hp h.1.1
  · exact beats_sound (by omega) hm (by omega) (by omega) hq hp h.1.2
  · intro lt;exact beats_sound (by omega) hm (by omega) (by omega) hq hp (h.2.resolve_left lt.ne)

lemma score_compare_forward {m i j : ℕ} {w v : ℝ} (hi : 1 ≤ i) (hij : i<j) (hj : j≤m)
    (hw : 1≤w) (hv : w<v) (h : broomScore m i w≤broomScore m j w) :
    broomScore m i v<broomScore m j v :=
  HeavyMono.pair_crossing (by exact_mod_cast hi) (by exact_mod_cast (show i+1≤j by omega)) (by exact_mod_cast hj) hw hv h

def Row.describes (r : Row) : Prop :=
  ∃ w∈Ioo r.left r.right,
  (∀ j,wins r.m j w ↔ j=r.before ∨ j=r.after) ∧
  (∀ u∈Ico r.left w,Strict r.m r.before u) ∧
  (∀ u∈Ioc w r.right,Strict r.m r.after u)

private lemma winner {m : ℕ} (hm : 0<m) (w : ℝ) : ∃ s,wins m s w :=
  HeavyMono.First.exists_best hm w
private lemma only_strict {m t : ℕ} {w : ℝ} (h : wins m t w) (only : ∀ j,wins m j w → j=t) :
    Strict m t w := by
  refine ⟨h.1,h.2.1,?_⟩
  intro j l u ne;apply lt_of_le_of_ne (h.2.2 j l u);intro e
  exact ne (only j ⟨l,u,fun i il iu=>e ▸ h.2.2 i il iu⟩)

theorem brackets {m s t : ℕ} {l u : ℝ} (hl : 1≤l) (hu : l<u) (ht : 1≤t) (hs : t<s) (hm : s≤m)
    (A : Strict m s l) (B : broomScore m t u<broomScore m s u)
    (leftOf : ∀ j,1≤j → j<t → broomScore m t u<broomScore m j u)
    (inside : ∀ j,t<j → j<s → broomScore m t l<broomScore m j l) :
    ∃ w∈Ioo l u,(∀ j,wins m j w ↔ j=s ∨ j=t) ∧
      (∀ v∈Ico l w,Strict m s v) ∧ (∀ v∈Ioc w u,Strict m t v) := by
  have tsm := hs.le.trans hm
  have wm := hl.trans hu.le
  have initial := A.2.2 t ht tsm hs.ne
  have C {j : ℕ} (l1 : 1≤j) (jm : j≤m) : ContinuousOn (broomScore m j) (Ici 1) :=
    fun v hv => (HeavyMono.First.score_cont l1 jm hv).continuousWithinAt
  have cont := ((C ht tsm).sub (C (j:=s) (by omega) hm)).mono
    (show Icc l u⊆Ici 1 from fun x hx=>hl.trans hx.1)
  obtain ⟨w,hw,eq⟩ := intermediate_value_Icc' hu.le cont (show (0:ℝ)∈Icc _ _ from ⟨(sub_neg.mpr B).le,(sub_pos.mpr initial).le⟩)
  have tie := sub_eq_zero.mp eq
  have low : l<w := lt_of_le_of_ne hw.1 (fun e=>by rw [←e] at tie;exact initial.ne tie.symm)
  have up : w<u := lt_of_le_of_ne hw.2 (fun e=>by rw [e] at tie;exact B.ne tie)
  have restrict' {j : ℕ} {v : ℝ} (lv : l≤v) (vu : v≤u) (win : wins m j v) : j=s ∨ j=t := by
    rcases lv.eq_or_lt with e|ltv
    · rw [←e] at win;exact Or.inl (A.only win)
    have le := HeavyMono.optimal_head_antitone A.1 A.2.1 win.1 win.2.1 hl ltv A.win.2.2 win.2.2
    rcases le.eq_or_lt with e|lt
    · exact Or.inl e
    rcases lt_trichotomy j t with jlt|e|jgt
    · have war := win.2.2 t ht tsm
      rcases vu.eq_or_lt with e|vlt
      · rw [e] at war;exact False.elim ((leftOf j win.1 jlt).not_le war)
      · have proj := score_compare_forward win.1 jlt tsm (hl.trans lv) vlt war
        exact False.elim (proj.asymm (leftOf j win.1 jlt))
    · exact Or.inr e
    · have dis := score_compare_forward ht jgt win.2.1 hl ltv (inside j jgt lt).le
      exact False.elim (dis.not_le (win.2.2 t ht tsm))
  have atw : wins m s w ∧ wins m t w := by
    obtain ⟨j,hj⟩ := winner (by omega : 0<m) w
    rcases restrict' hw.1 hw.2 hj with rfl|rfl
    · exact ⟨hj,ht,tsm,fun a l u=>tie ▸ hj.2.2 a l u⟩
    · exact ⟨⟨by omega,hm,fun a l u=>tie.symm ▸ hj.2.2 a l u⟩,hj⟩
  refine ⟨w,⟨low,up⟩,fun j=>⟨restrict' hw.1 hw.2,?_⟩,?_,?_⟩
  · rintro (rfl|rfl);exact atw.1;exact atw.2
  · intro v mem
    have only (j : ℕ) (g : wins m j v) : j=s := by
      rcases restrict' mem.1 (mem.2.le.trans hw.2) g with e|rfl
      · exact e
      · exact False.elim ((score_compare_forward ht hs hm (hl.trans mem.1) mem.2 (g.2.2 s (by omega) hm)).ne tie)
    obtain ⟨j,best⟩ := winner (by omega : 0<m) v
    exact only_strict (only j best ▸ best) only
  · intro v mem
    have only (j : ℕ) (g : wins m j v) : j=t := by
      rcases restrict' (hw.1.trans mem.1.le) mem.2 g with rfl|e
      · exact False.elim ((score_compare_forward ht hs hm (hl.trans hw.1) mem.1 tie.le).not_le (g.2.2 t ht tsm))
      · exact e
    obtain ⟨j,best⟩ := winner (by omega : 0<m) v
    exact only_strict (only j best ▸ best) only

theorem Row.sound (r : Row) (cert : r.ok=true) : r.describes := by
  obtain ⟨m,s,t,p,q,a,b⟩ := r
  simp only [Row.ok,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨hq,hb,qp,ord,ht,ts,sm⟩,loc⟩,more⟩ := cert
  have pl : 1≤(p:ℝ)/q := (one_le_div (by exact_mod_cast hq)).mpr (by exact_mod_cast qp)
  have prop : (p:ℝ)/q<(a:ℝ)/b := (div_lt_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hb)).mpr (by exact_mod_cast ord)
  have ba : b≤a := by exact_mod_cast ((one_le_div (by exact_mod_cast hb)).mp (pl.trans prop.le))
  apply brackets pl prop ht ts sm (localOK_sound (by omega) sm hq qp loc)
  · split_ifs at more with e
    · subst t;simp only [Bool.and_eq_true] at more;exact beats_sound (by omega) (by omega) (by omega) sm hb ba more.2
    · simp only [Bool.and_eq_true,beq_iff_eq] at more
      exact (localOK_sound (by omega) (by omega : t≤m) hb ba more.2).2.2 s (by omega) sm ts.ne'
  · intro j jl jt;split_ifs at more with e
    · omega
    · simp only [Bool.and_eq_true,beq_iff_eq] at more
      exact (localOK_sound (by omega) (by omega : t≤m) hb ba more.2).2.2 _ jl (by omega) jt.ne
  · intro j jl ju;split_ifs at more with e
    · subst t;simp only [Bool.and_eq_true] at more;exact skipBeat_ok sm hq qp more.1 j (by omega) ju
    · simp only [Bool.and_eq_true,beq_iff_eq] at more;omega
end BroomPhase
