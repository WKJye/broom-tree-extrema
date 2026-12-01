import PhaseRows
noncomputable section
open HeavyJump Real Set
open scoped Classical
namespace BroomPhase

def Row.atSwitch (r : Row) (w : ℝ) : Prop := w∈Ioo r.left r.right ∧
  (∀ j,wins r.m j w ↔ j=r.before ∨ j=r.after) ∧
  (∀ v∈Ico r.left w,Strict r.m r.before v) ∧ (∀ v∈Ioc w r.right,Strict r.m r.after v)
def Row.time (r : Row) := if h : ∃ w,r.atSwitch w then h.choose else 1
lemma Row.time_spec {r : Row} (h : r.ok=true) : r.atSwitch r.time := by
  have ex : ∃ w,r.atSwitch w := r.sound h
  rw [Row.time,dif_pos ex];exact ex.choose_spec
lemma Row.params {r : Row} (cert : r.ok=true) :
    0<r.q ∧ 0<r.b ∧ 1≤r.left ∧ r.left<r.right ∧ 1≤r.after ∧ r.after<r.before ∧ r.before≤r.m := by
  obtain ⟨m,s,t,p,q,a,b⟩ := r
  simp only [Row.ok,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨hq,hb,hp,ord,ht,hst,hm⟩,_⟩,_⟩ := cert
  refine ⟨hq,hb,(one_le_div (by exact_mod_cast hq)).mpr (by exact_mod_cast hp),?_,ht,hst,hm⟩
  exact (div_lt_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hb)).mpr (by exact_mod_cast ord)
def transition (m : ℕ) (w : ℝ) : Prop := ∃ i j,i≠j ∧ wins m i w ∧ wins m j w
lemma Strict.noTransition {m s : ℕ} {w : ℝ} (h : Strict m s w) : ¬transition m w := by
  rintro ⟨i,j,ne,a,b⟩;exact ne ((h.only a).trans (h.only b).symm)
lemma Row.has_transition {r : Row} (h : r.ok=true) : transition r.m r.time := by
  have v := r.time_spec h
  have p := r.params h
  exact ⟨r.before,r.after,p.2.2.2.2.2.1.ne',(v.2.1 _).mpr (Or.inl rfl),(v.2.1 _).mpr (Or.inr rfl)⟩

lemma between_strict {m s : ℕ} {l w u : ℝ} (hl : 1≤l) (lw : l≤w) (wu : w≤u)
    (a : Strict m s l) (b : Strict m s u) : Strict m s w := by
  rcases lw.eq_or_lt with e|v
  · simpa [←e] using a
  rcases wu.eq_or_lt with e|x
  · simpa [e] using b
  have sole (j : ℕ) (g : wins m j w) : j=s := by
    have lo := HeavyMono.optimal_head_antitone a.1 a.2.1 g.1 g.2.1 hl v a.win.2.2 g.2.2
    have hi := HeavyMono.optimal_head_antitone g.1 g.2.1 b.1 b.2.1 (hl.trans lw) x g.2.2 b.win.2.2
    omega
  obtain ⟨j,win⟩ := HeavyMono.First.exists_best (by have := a.1;have := a.2.1;omega : 0<m) w
  have eq := sole j win
  subst j
  exact ⟨win.1,win.2.1,fun i il iu ne=>lt_of_le_of_ne (win.2.2 i il iu)
    (fun eq=>ne (sole i ⟨il,iu,fun j l u=>eq ▸ win.2.2 j l u⟩))⟩

def chain (m s p q : ℕ) : List Row→Bool
  | [] => s==1
  | r::rs => decide (r.m=m ∧ r.before=s ∧ p*r.q≤r.p*q) && chain m r.after r.a r.b rs

lemma chain_all {m s p q : ℕ} {rs : List Row} (h : chain m s p q rs=true) :
    ∀ r∈rs,r.m=m := by
  induction rs generalizing s p q with
  | nil => simp
  | cons a rs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.mem_cons];rintro r (rfl|mem)
    · exact h.1.1
    · exact ih h.2 r mem

theorem full_axis {m s p q : ℕ} {rs : List Row} (good : ∀ r∈rs,r.ok=true)
    (ord : chain m s p q rs=true) (q0 : 0<q) (pq : q≤p)
    (start : Strict m s ((p:ℝ)/q)) : ∀ w, (p:ℝ)/q≤w →
    (transition m w ↔ ∃ r∈rs,w=r.time) := by
  have hl : 1≤(p:ℝ)/q := (one_le_div (by exact_mod_cast q0)).mpr (by exact_mod_cast pq)
  induction rs generalizing s p q with
  | nil =>
    simp only [chain,beq_iff_eq] at ord
    subst s;intro w hw
    have strict : Strict m 1 w := by
      rcases hw.eq_or_lt with e|e
      · simpa [e] using start
      exact ⟨by decide,start.2.1,fun j h1 h2 ne=>after_terminal start.win hl e (by omega) h2⟩
    simp [strict.noTransition]
  | cons r rest ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at ord
    have cert := good r (by simp)
    have v := r.time_spec cert
    have pars := r.params cert
    have G : ∀ x∈rest,x.ok=true := fun x mem=>good x (by simp [mem])
    have hleft : (p:ℝ)/q≤r.left :=
      (div_le_div_iff₀ (by exact_mod_cast q0) (by exact_mod_cast pars.1)).mpr (by exact_mod_cast ord.1.2.2)
    have startR := v.2.2.2 r.right ⟨v.1.2,le_rfl⟩
    have hEnd : r.b≤r.a := by exact_mod_cast ((one_le_div (by exact_mod_cast pars.2.1)).mp (pars.2.2.1.trans pars.2.2.2.1.le))
    rw [ord.1.1] at startR
    have next := ih G ord.2 pars.2.1 hEnd startR ((one_le_div (by exact_mod_cast pars.2.1)).mpr (by exact_mod_cast hEnd))
    intro w hw
    constructor
    · intro tr
      rcases lt_trichotomy w r.time with below|same|above
      · exfalso
        have fail : Strict r.m r.before w := by
          rcases le_total r.left w with inside|earlier
          · exact v.2.2.1 _ ⟨inside,below⟩
          · rw [ord.1.1,ord.1.2.1]
            have base := v.2.2.1 r.left ⟨le_rfl,v.1.1⟩
            rw [ord.1.1,ord.1.2.1] at base
            exact between_strict hl hw earlier start base
        rw [ord.1.1] at fail;exact fail.noTransition tr
      · exact ⟨r,by simp,same⟩
      · rcases le_total r.right w with later|mid
        · obtain ⟨x,xin,eq⟩ := (next w later).mp tr
          exact ⟨x,by simp [xin],eq⟩
        · have good := v.2.2.2 w ⟨above,mid⟩
          rw [ord.1.1] at good;exact False.elim (good.noTransition tr)
    · rintro ⟨x,hx,rfl⟩
      have tr := x.has_transition (good x hx)
      rcases List.mem_cons.mp hx with e|e
      · subst x;simpa [ord.1.1] using tr
      · simpa [chain_all ord.2 x e] using tr

/-- Return the complete set of minimizers at w. Rows are read in their CSV order. -/
def selected (s : ℕ) (w : ℝ) : List Row→Set ℕ
  | [] => {s}
  | r::rest => if w≤r.right then
      if w<r.time then {s} else if w=r.time then {r.before,r.after} else {r.after}
    else selected r.after w rest

lemma winners_of_strict {m s : ℕ} {w : ℝ} (h : Strict m s w) : {j | wins m j w}={s} := by
  ext j
  exact ⟨h.only,fun e=>by change j=s at e;subst j;exact h.win⟩

theorem full_winners {m s p q : ℕ} {rs : List Row} (good : ∀ r∈rs,r.ok=true)
    (ord : chain m s p q rs=true) (q0 : 0<q) (pq : q≤p)
    (start : Strict m s ((p:ℝ)/q)) : ∀ w, (p:ℝ)/q≤w →
    {j | wins m j w}=selected s w rs := by
  have hl : 1≤(p:ℝ)/q := (one_le_div (by exact_mod_cast q0)).mpr (by exact_mod_cast pq)
  induction rs generalizing s p q with
  | nil =>
    simp only [chain,beq_iff_eq] at ord
    subst s;intro w hw
    apply winners_of_strict
    rcases hw.eq_or_lt with e|e
    · simpa [e] using start
    exact ⟨by decide,start.2.1,fun j h1 h2 ne=>after_terminal start.win hl e (by omega) h2⟩
  | cons r rest ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at ord
    have cert := good r (by simp)
    have v := r.time_spec cert
    have pars := r.params cert
    have G : ∀ x∈rest,x.ok=true := fun x mem=>good x (by simp [mem])
    have hleft : (p:ℝ)/q≤r.left :=
      (div_le_div_iff₀ (by exact_mod_cast q0) (by exact_mod_cast pars.1)).mpr (by exact_mod_cast ord.1.2.2)
    have startR := v.2.2.2 r.right ⟨v.1.2,le_rfl⟩
    have hEnd : r.b≤r.a := by exact_mod_cast ((one_le_div (by exact_mod_cast pars.2.1)).mp (pars.2.2.1.trans pars.2.2.2.1.le))
    rw [ord.1.1] at startR
    have next := ih G ord.2 pars.2.1 hEnd startR ((one_le_div (by exact_mod_cast pars.2.1)).mpr (by exact_mod_cast hEnd))
    intro w hw
    dsimp only [selected]
    split_ifs with inside below same
    · apply winners_of_strict
      rcases le_total r.left w with h|h
      · simpa [ord.1.1,ord.1.2.1] using (v.2.2.1 w ⟨h,below⟩)
      · have l := v.2.2.1 r.left ⟨le_rfl,v.1.1⟩
        rw [ord.1.1,ord.1.2.1] at l
        exact between_strict hl hw h start l
    · subst w;ext j
      simpa [←ord.1.1] using v.2.1 j
    · have right : r.time<w := by rcases lt_trichotomy w r.time with l|e|h <;> simp_all
      exact winners_of_strict (ord.1.1 ▸ v.2.2.2 w ⟨right,inside⟩)
    · exact next w (le_of_not_ge inside)
end BroomPhase
