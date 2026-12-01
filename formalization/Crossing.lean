import Secants

noncomputable section
open Real Set
namespace HeavyMono

/-- Scaled J¹ score, head size s+1, total number of leaves m+1. -/
def massDen (m s w : ℝ) := (m-s+1)*(w+(m+s)/2)
def score (m s w : ℝ) := numer m s w/massDen m s w
def monitor (m t s w : ℝ) := log (qnum t s w) + log (w+(m+t)/2) -
    log (numer m t w) - log (gap t s w)
def compareRatio (m t s w : ℝ) :=
    (qnum t s w*(w+(m+t)/2))/(numer m t w*gap t s w)

lemma numer_deriv {w t m : ℝ} (hw : 0<w) (ht : 0<w+t) (hm : 0<w+m) :
    HasDerivAt (numer m t) (numerD m t w) w :=
  (h_deriv hw hm).sub ((h_deriv hw ht).const_mul (a t))

lemma monitor_deriv {m t s w : ℝ} (hw : 1≤w) (ht : 1≤t) (hs : t+1≤s) (hm : s≤m) :
    HasDerivAt (monitor m t s)
      (q t s w+1/(w+(m+t)/2)-numerD m t w/numer m t w-1/gap t s w) w := by
  have hw0 : 0<w := by linarith
  have ts : t<s := by linarith
  have qD := (qnum_deriv hw0 (by linarith : 0<w+s) (by linarith : 0<w+t)).log (qnum_pos hw ht ts).ne'
  have pD := (numer_deriv hw0 (by linarith : 0<w+t) (by linarith : 0<w+m)).log
    (numer_pos hw ht (ts.trans_le hm)).ne'
  have y := ((hasDerivAt_id w).add_const ((m+t)/2)).log (by linarith : w+(m+t)/2≠0)
  have dg : HasDerivAt (gap t s) 1 w := (hasDerivAt_id w).add_const _
  have d := dg.log (by dsimp [gap]; linarith)
  exact ((qD.add y).sub pD).sub d

lemma monitor_anti {m t s : ℝ} (ht : 1≤t) (hs : t+1≤s) (hm : s≤m) :
    StrictAntiOn (monitor m t s) (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun w hw => (monitor_deriv hw ht hs hm).continuousAt.continuousWithinAt
  intro w hw'
  have hw : 1≤w := interior_subset hw'
  rw [(monitor_deriv hw ht hs hm).deriv]
  have h0 := offset_anti hw ht hs hm
  have h1 := q_le_numer_logderiv hw ht (show t<m by linarith)
  have hpos : 0<gap t m w := by dsimp [gap]; linarith
  have h2 : 1/(w+(m+t)/2)<1/gap t m w := one_div_lt_one_div_of_lt hpos (by dsimp [gap]; linarith)
  linarith

lemma ratio_anti {m t s : ℝ} (ht : 1≤t) (hs : t+1≤s) (hm : s≤m) :
    StrictAntiOn (compareRatio m t s) (Ici 1) := by
  have ts : t<s := by linarith
  have facts (w : ℝ) (hw : 1≤w) : 0<compareRatio m t s w ∧
      log (compareRatio m t s w)=monitor m t s w := by
    have hp := numer_pos hw ht (ts.trans_le hm)
    have hq := qnum_pos hw ht ts
    have hy : 0<w+(m+t)/2 := by linarith
    have hd : 0<gap t s w := by dsimp [gap]; linarith
    refine ⟨div_pos (mul_pos hq hy) (mul_pos hp hd), ?_⟩
    simp only [compareRatio, monitor, log_div (mul_pos hq hy).ne' (mul_pos hp hd).ne',
      log_mul hq.ne' hy.ne',log_mul hp.ne' hd.ne']
    ring
  intro w hw v hv hwv
  apply (log_lt_log_iff (facts v hv).1 (facts w hw).1).mp
  rw [(facts w hw).2,(facts v hv).2]
  exact monitor_anti ht hs hm hw hv hwv

private lemma score_rel {m t s w : ℝ} (hw : 1≤w) (ht : 1≤t) (hs : t+1≤s) (hm : s≤m) :
    (score m t w≤score m s w ↔ compareRatio m t s w ≤ (s-t)/(m-t+1)) ∧
    (score m t w<score m s w ↔ compareRatio m t s w < (s-t)/(m-t+1)) := by
  have hb : 0<massDen m s w := by unfold massDen; apply mul_pos <;> linarith
  have ha : 0<massDen m t w := by unfold massDen; apply mul_pos <;> linarith
  have ht0 : 0<m-t+1 := by linarith
  have hn := numer_pos hw ht (show t<m by linarith)
  have hd : 0<gap t s w := by unfold gap; linarith
  have NP : numer m s w=numer m t w-qnum t s w := by unfold numer qnum; ring
  have iden :
      numer m s w*massDen m t w-numer m t w*massDen m s w =
      (s-t)*(numer m t w*gap t s w) - (qnum t s w*(w+(m+t)/2))*(m-t+1) := by
    rw [NP]; unfold massDen gap; ring
  simp only [score, compareRatio, div_le_div_iff₀ ha hb, div_lt_div_iff₀ ha hb,
    div_le_div_iff₀ (mul_pos hn hd) ht0,div_lt_div_iff₀ (mul_pos hn hd) ht0]
  constructor <;> constructor <;> intro hi <;> linarith only [hi,iden]

/-- Any pair of permissible head sizes crosses in only one direction, for all real weights. -/
theorem pair_crossing {m t s w v : ℝ} (ht : 1≤t) (hs : t+1≤s) (hm : s≤m)
    (hw : 1≤w) (hwv : w<v) (hshort : score m t w≤score m s w) :
    score m t v<score m s v := by
  have hv := hw.trans hwv.le
  exact (score_rel hv ht hs hm).2.mpr ((ratio_anti ht hs hm hw hv hwv).trans_le
    ((score_rel hw ht hs hm).1.mp hshort))

/-- All global minimizers among the finite list of broom heads are ordered between different weights,
including minimizers which only occur at a tie. The head contains s ordinary leaves plus one heavy leaf. -/
theorem optimal_head_antitone {m t s : ℕ} {w v : ℝ} (ht : 1≤t) (htm : t≤m)
    (hs : 1≤s) (hsm : s≤m) (hw : 1≤w) (hwv : w<v)
    (htBest : ∀ j : ℕ, 1≤j → j≤m → score m t w ≤ score m j w)
    (hsBest : ∀ j : ℕ, 1≤j → j≤m → score m s v ≤ score m j v) : s≤t := by
  by_contra h
  have hts : t+1≤s := by omega
  exact (not_lt_of_ge (hsBest t ht htm))
    (pair_crossing (by exact_mod_cast ht) (by exact_mod_cast hts) (by exact_mod_cast hsm)
      hw hwv (htBest s hs hsm))

end HeavyMono
