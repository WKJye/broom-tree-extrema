import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace HeavyJump
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- The numerator used in all comparisons. -/
def H (s w : ℝ) := (w+s)*Real.log (w+s)-w*Real.log w
def F (s w : ℝ) := (1-Real.log 2 / Real.log (1+s))*H s w
def T (s w : ℝ) := F s w / ((s-1)*(w+s/2))
def C (n w : ℝ) := H (n-1) w / ((n-1)*(w+n/2))

private def approx (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => approx x n + x^(n+1)/(n+1)

private lemma approx_eq (x : ℝ) (n : ℕ) :
    approx x n = ∑ i ∈ Finset.range n, x ^ (i+1) / ((i:ℝ)+1) := by
  induction n with
  | zero => simp [approx]
  | succ n ih => simp [approx, ih, Finset.sum_range_succ]

private lemma log_box (x L U : ℝ) (n : ℕ) (hx : |x| < 1)
    (hl : L ≤ -approx x n - |x|^(n+1)/(1-|x|))
    (hu : -approx x n + |x|^(n+1)/(1-|x|) ≤ U) :
    L ≤ Real.log (1-x) ∧ Real.log (1-x) ≤ U := by
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [← approx_eq] at h
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor <;> linarith

private lemma log2 : (346573590279/500000000000) ≤ Real.log 2 ∧ Real.log 2 ≤ (693147180561/1000000000000) := by
  have h := log_box (1/2) (-(693147180561/1000000000000)) (-(346573590279/500000000000)) 46
    (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/2))]) (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/2))])
    (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/2))])
  rw [show (1:ℝ)-1/2=2⁻¹ by norm_num,Real.log_inv] at h
  constructor <;> linarith [h.1,h.2]

private lemma log_3_1 : (1098612287/1000000000) ≤ Real.log (3) ∧ Real.log (3) ≤ (109861229/100000000) := by
  have h := log_box (1/4) ((-287682072453/1000000000000)) ((-5753641449/20000000000)) 29
    (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/4))]) (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/4))])
    (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/4))])
  have h₂ := log2
  have hlog : Real.log (3) = 2*Real.log 2 + Real.log (1-((1/4))) := by
    conv_lhs => rw [show (3:ℝ) = (2:ℝ)^2 * (1-((1/4))) by norm_num]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,hlog]

private lemma log_45_2 : (778378827/250000000) ≤ Real.log ((45/2)) ∧ Real.log ((45/2)) ≤ (3113515311/1000000000) := by
  have h := log_box (19/64) ((-352220593591/1000000000000)) ((-88055148397/250000000000)) 29
    (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (19/64))]) (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (19/64))])
    (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (19/64))])
  have h₂ := log2
  have hlog : Real.log ((45/2)) = 5*Real.log 2 + Real.log (1-((19/64))) := by
    conv_lhs => rw [show ((45/2):ℝ) = (2:ℝ)^5 * (1-((19/64))) by norm_num]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,hlog]

private lemma log_49_2 : (799668279/250000000) ≤ Real.log ((49/2)) ∧ Real.log ((49/2)) ≤ (3198673119/1000000000) := by
  have h := log_box (15/64) ((-267062785251/1000000000000)) ((-8345712039/31250000000)) 29
    (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (15/64))]) (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (15/64))])
    (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (15/64))])
  have h₂ := log2
  have hlog : Real.log ((49/2)) = 5*Real.log 2 + Real.log (1-((15/64))) := by
    conv_lhs => rw [show ((49/2):ℝ) = (2:ℝ)^5 * (1-((15/64))) by norm_num]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,hlog]

private lemma log_51_2 : (3238678451/1000000000) ≤ Real.log ((51/2)) ∧ Real.log ((51/2)) ≤ (1619339227/500000000) := by
  have h := log_box (13/64) ((-227057450637/1000000000000)) ((-113528725317/500000000000)) 29
    (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (13/64))]) (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (13/64))])
    (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (13/64))])
  have h₂ := log2
  have hlog : Real.log ((51/2)) = 5*Real.log 2 + Real.log (1-((13/64))) := by
    conv_lhs => rw [show ((51/2):ℝ) = (2:ℝ)^5 * (1-((13/64))) by norm_num]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,hlog]

private lemma log_91_2 : (954428081/250000000) ≤ Real.log ((91/2)) ∧ Real.log ((91/2)) ≤ (3817712327/1000000000) := by
  have h := log_box (37/128) ((-85292689351/250000000000)) ((-341170757401/1000000000000)) 29
    (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (37/128))]) (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (37/128))])
    (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (37/128))])
  have h₂ := log2
  have hlog : Real.log ((91/2)) = 6*Real.log 2 + Real.log (1-((37/128))) := by
    conv_lhs => rw [show ((91/2):ℝ) = (2:ℝ)^6 * (1-((37/128))) by norm_num]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,hlog]

private lemma log_23_1 : (1567747107/500000000) ≤ Real.log (23) ∧ Real.log (23) ≤ (3135494217/1000000000) := by
  have h := log_box (9/32) ((-41280210859/125000000000)) ((-330241686869/1000000000000)) 29
    (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (9/32))]) (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (9/32))])
    (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (9/32))])
  have h₂ := log2
  have hlog : Real.log (23) = 5*Real.log 2 + Real.log (1-((9/32))) := by
    conv_lhs => rw [show (23:ℝ) = (2:ℝ)^5 * (1-((9/32))) by norm_num]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,hlog]

private lemma log_25_1 : (3218875823/1000000000) ≤ Real.log (25) ∧ Real.log (25) ≤ (1609437913/500000000) := by
  have h := log_box (7/32) ((-246860077933/1000000000000)) ((-24686007793/100000000000)) 29
    (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (7/32))]) (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (7/32))])
    (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (7/32))])
  have h₂ := log2
  have hlog : Real.log (25) = 5*Real.log 2 + Real.log (1-((7/32))) := by
    conv_lhs => rw [show (25:ℝ) = (2:ℝ)^5 * (1-((7/32))) by norm_num]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,hlog]

private lemma log_26_1 : (3258096537/1000000000) ≤ Real.log (26) ∧ Real.log (26) ≤ (162904827/50000000) := by
  have h := log_box (3/16) ((-10381968239/50000000000)) ((-207639364777/1000000000000)) 29
    (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/16))]) (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/16))])
    (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/16))])
  have h₂ := log2
  have hlog : Real.log (26) = 5*Real.log 2 + Real.log (1-((3/16))) := by
    conv_lhs => rw [show (26:ℝ) = (2:ℝ)^5 * (1-((3/16))) by norm_num]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,hlog]

private lemma log_47_1 : (9625369/2500000) ≤ Real.log (47) ∧ Real.log (47) ≤ (3850147603/1000000000) := by
  have h := log_box (17/64) ((-308735481651/1000000000000)) ((-19295967603/62500000000)) 29
    (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (17/64))]) (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (17/64))])
    (by norm_num [approx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (17/64))])
  have h₂ := log2
  have hlog : Real.log (47) = 6*Real.log 2 + Real.log (1-((17/64))) := by
    conv_lhs => rw [show (47:ℝ) = (2:ℝ)^6 * (1-((17/64))) by norm_num]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,hlog]

private lemma head_three_factor :
    0.369070244 ≤ 1-Real.log 2 / Real.log 3 ∧
    1-Real.log 2 / Real.log 3 ≤ 0.369070249 := by
  have a := log2
  have b := log_3_1
  have bp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · have ha : Real.log 2 / Real.log 3 ≤ 1-0.369070244 := by
      apply (div_le_iff₀ bp).mpr
      linarith only [a.2,b.1]
    linarith
  · have ha : 1-0.369070249 ≤ Real.log 2 / Real.log 3 := by
      apply (le_div_iff₀ bp).mpr
      linarith only [a.1,b.2]
    linarith

private lemma head_four_factor : (1-Real.log 2/Real.log 4) = (1/2:ℝ) := by
  have h₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast
  field_simp
  ring

private lemma h_2_45 : (1662679/200000) ≤ H 2 (45/2) ∧ H 2 (45/2) ≤ (4156699/500000) := by
  have a := log_49_2
  have b := log_45_2
  unfold H
  rw [show ((45/2):ℝ)+2=(49/2) by norm_num]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

private lemma t_2_45 : (652813/5000000) ≤ T 2 (45/2) ∧ T 2 (45/2) ≤ (1305631/10000000) := by
  have h := h_2_45
  unfold T F
  rw [show (1:ℝ)+2=3 by norm_num, show ((2:ℝ)-1)*((45/2)+2/2)=(47/2) by norm_num]
  have a := head_three_factor
  have prodL := mul_le_mul a.1 h.1 (by norm_num : (0:ℝ) ≤ (1662679/200000)) (by linarith [a.1] : 0 ≤ 1-Real.log 2/Real.log 3)
  have prodU := mul_le_mul a.2 h.2 (by linarith [h.1] : 0 ≤ H 2 (45/2)) (by norm_num : (0:ℝ) ≤ 0.369070249)
  constructor <;> linarith only [prodL,prodU]

private lemma h_3_45 : (2506441/200000) ≤ H 3 (45/2) ∧ H 3 (45/2) ≤ (783263/62500) := by
  have a := log_51_2
  have b := log_45_2
  unfold H
  rw [show ((45/2):ℝ)+3=(51/2) by norm_num]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

private lemma t_3_45 : (326359/2500000) ≤ T 3 (45/2) ∧ T 3 (45/2) ≤ (1305441/10000000) := by
  have h := h_3_45
  unfold T F
  rw [show (1:ℝ)+3=4 by norm_num, show ((3:ℝ)-1)*((45/2)+3/2)=48 by norm_num]
  rw [head_four_factor]
  constructor <;> linarith only [h.1,h.2]

private lemma h_23_45 : (20730363/200000) ≤ H 23 (45/2) ∧ H 23 (45/2) ≤ (51825909/500000) := by
  have a := log_91_2
  have b := log_45_2
  unfold H
  rw [show ((45/2):ℝ)+23=(91/2) by norm_num]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

private lemma c_24_45 : (1306259/10000000) ≤ C 24 (45/2) ∧ C 24 (45/2) ≤ (163283/1250000) := by
  have h := h_23_45
  unfold C
  rw [show (24:ℝ)-1=23 by norm_num, show (23:ℝ)*((45/2)+24/2)=(1587/2) by norm_num]
  constructor <;> linarith only [h.1,h.2]

private lemma h_2_23 : (8355527/1000000) ≤ H 2 23 ∧ H 2 23 ≤ (835553/100000) := by
  have a := log_25_1
  have b := log_23_1
  unfold H
  rw [show (23:ℝ)+2=25 by norm_num]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

private lemma t_2_23 : (256981/2000000) ≤ T 2 23 ∧ T 2 23 ≤ (128491/1000000) := by
  have h := h_2_23
  unfold T F
  rw [show (1:ℝ)+2=3 by norm_num, show ((2:ℝ)-1)*(23+2/2)=24 by norm_num]
  have a := head_three_factor
  have prodL := mul_le_mul a.1 h.1 (by norm_num : (0:ℝ) ≤ (8355527/1000000)) (by linarith [a.1] : 0 ≤ 1-Real.log 2/Real.log 3)
  have prodU := mul_le_mul a.2 h.2 (by linarith [h.1] : 0 ≤ H 2 23) (by norm_num : (0:ℝ) ≤ 0.369070249)
  constructor <;> linarith only [prodL,prodU]

private lemma h_3_23 : (6297071/500000) ≤ H 3 23 ∧ H 3 23 ≤ (2518829/200000) := by
  have a := log_26_1
  have b := log_23_1
  unfold H
  rw [show (23:ℝ)+3=26 by norm_num]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

private lemma t_3_23 : (642557/5000000) ≤ T 3 23 ∧ T 3 23 ≤ (1285119/10000000) := by
  have h := h_3_23
  unfold T F
  rw [show (1:ℝ)+3=4 by norm_num, show ((3:ℝ)-1)*(23+3/2)=49 by norm_num]
  rw [head_four_factor]
  constructor <;> linarith only [h.1,h.2]

private lemma h_24_23 : (108840569/1000000) ≤ H 24 23 ∧ H 24 23 ≤ (27210143/250000) := by
  have a := log_47_1
  have b := log_23_1
  unfold H
  rw [show (23:ℝ)+24=47 by norm_num]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

private lemma c_25_23 : (1277469/10000000) ≤ C 25 23 ∧ C 25 23 ≤ (638737/5000000) := by
  have h := h_24_23
  unfold C
  rw [show (25:ℝ)-1=24 by norm_num, show (24:ℝ)*(23+25/2)=852 by norm_num]
  constructor <;> linarith only [h.1,h.2]


 /-- Four sign checks on the actual real logarithms for the 24/25 cutoff. -/
theorem cutoff_four_signs :
    T 3 (45/2) < T 2 (45/2) ∧ T 2 (45/2) < C 24 (45/2) ∧
    T 2 23 < T 3 23 ∧ C 25 23 < T 3 23 := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [t_3_45.2,t_2_45.1]
  · linarith only [t_2_45.2,c_24_45.1]
  · linarith only [t_2_23.2,t_3_23.1]
  · linarith only [c_25_23.2,t_3_23.1]

end
end HeavyJump
