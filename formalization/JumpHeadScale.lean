import JumpSharp

noncomputable section
namespace HeavyJump
open Real Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Valid for any choice among terminal co-optima when more than one exists. -/
def terminalChoice (s : ℕ → ℕ) :=
  ∀ᶠ m : ℕ in atTop, 2≤s m ∧ wins m (s m) (last m)
def nVal (m : ℕ) : ℝ := (m:ℝ)+1
def nLog (m : ℕ) := log (nVal m)
private lemma npos (m : ℕ) : 0<nVal m := by unfold nVal; positivity
lemma nVal_top : Tendsto nVal atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
lemma nLog_top : Tendsto nLog atTop atTop := tendsto_log_atTop.comp nVal_top
private lemma wScaled : Tendsto (fun m => last m/(nVal m*nLog m)) atTop (𝓝 (1/(2*log 2))) := last_sharp

lemma weight_over_n_top : Tendsto (fun m : ℕ => last m/nVal m) atTop atTop := by
  have c : 0<1/(2*log 2) := by positivity
  have e := wScaled.pos_mul_atTop c nLog_top
  apply e.congr'
  filter_upwards [nLog_top.eventually_gt_atTop 0] with m hm
  change last m/(nVal m*nLog m)*nLog m = last m/nVal m
  field_simp [(npos m).ne',hm.ne']; ring

theorem terminal_head_atTop {s : ℕ → ℕ} (h : terminalChoice s) : Tendsto (fun m => (s m:ℝ)) atTop atTop := by
  have lTop : Tendsto (fun m => log (1+(s m:ℝ))) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (weight_over_n_top.const_mul_atTop (show 0<(1/4:ℝ) by norm_num))
    filter_upwards [h,eventually_ge_atTop (4:ℕ)] with m hb hm
    obtain ⟨hs,hb⟩ := hb
    have sp : (2:ℝ)≤s m := by exact_mod_cast hs
    have q := log_per_leaf_anti (show 1≤(2:ℝ) by norm_num) (show 1≤(s m:ℝ) by linarith) sp
    change log (1+(s m:ℝ))/(s m:ℝ) ≤ log (1+(2:ℝ))/2 at q
    norm_num1 at q
    have b := relaxed hm hs hb
    have wp := (last_spec hm).1
    have low := mul_le_mul_of_nonneg_right (show 1/8 ≤ log 2 - log (1+(s m:ℝ))/(s m:ℝ) by linarith only [q,margin]) (show 0≤2*last m by linarith)
    change (1/4)*(last m/nVal m) ≤ log (1+(s m:ℝ))
    rw [← mul_div_assoc,div_le_iff₀ (npos m)]
    change _ ≤ log _*((m:ℝ)+1)
    linarith only [low,b]
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [lTop.eventually_ge_atTop (log (1+max 0 b))] with m hm
  have h1 : 0<1+max 0 b := by linarith only [le_max_left (0:ℝ) b]
  have e := (log_le_log_iff h1 (show 0<1+(s m:ℝ) by positivity)).mp hm
  linarith only [e, le_max_right (0:ℝ) b]

private theorem squeezed_head {s : ℕ → ℕ} (hs : terminalChoice s) :
    Tendsto (fun m => (log 2-log (1+(s m:ℝ))/(s m:ℝ))*(2*(last m/(nVal m*nLog m)))) atTop (𝓝 1)
    ∧ ∀ᶠ m : ℕ in atTop,
      (log 2-log (1+(s m:ℝ))/(s m:ℝ))*(2*(last m/(nVal m*nLog m))) ≤
        (1-(s m:ℝ)/nVal m)*(log (1+(s m:ℝ))/nLog m) ∧
      0≤1-(s m:ℝ)/nVal m ∧ 1-(s m:ℝ)/nVal m ≤ 1 ∧
      0≤log (1+(s m:ℝ))/nLog m ∧ log (1+(s m:ℝ))/nLog m ≤ 1 := by
  have z := logPerLeaf_zero.comp (terminal_head_atTop hs)
  constructor
  · have e := ((tendsto_const_nhds (x:=log 2)).sub z).mul (wScaled.const_mul 2)
    have hlog := (log_pos (show (1:ℝ)<2 by norm_num)).ne'
    have eq : (log 2-0)*(2*(1/(2*log 2)))=1 := by field_simp; ring
    rw [eq] at e
    exact e
  filter_upwards [hs,eventually_ge_atTop (4:ℕ),nLog_top.eventually_gt_atTop 0] with m v hm hl
  obtain ⟨hp,hb⟩ := v
  have sp : (2:ℝ)≤s m := by exact_mod_cast hp
  have sm : (s m:ℝ)≤m := by exact_mod_cast hb.2.1
  let n:=nVal m
  let l:=log (1+(s m:ℝ))
  let d:=log 2-l/(s m:ℝ)
  have np : 0<n := npos m
  have lp : 0≤l := log_nonneg (by linarith)
  have sn : (s m:ℝ)≤n := by dsimp [n,nVal]; linarith
  have q := log_per_leaf_anti (show 1≤(2:ℝ) by norm_num) (show 1≤(s m:ℝ) by linarith) sp
  change l/(s m:ℝ)≤log (1+(2:ℝ))/2 at q
  norm_num1 at q
  have dp : 0≤d := by dsimp [d]; linarith only [q,margin]
  have b := terminal_size_inequality hm hp hb
  change d*(2*last m+n) ≤ (1-1/(s m:ℝ))*(n-(s m:ℝ))*l at b
  have drop : d*(2*last m) ≤ (n-(s m:ℝ))*l := by
    calc
      _ ≤ d*(2*last m+n) := mul_le_mul_of_nonneg_left (by linarith) dp
      _ ≤ (1-1/(s m:ℝ))*(n-(s m:ℝ))*l := b
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ lp
        simpa using mul_le_mul_of_nonneg_right (sub_le_self 1 (show 0≤1/(s m:ℝ) by positivity)) (sub_nonneg.mpr sn)
  have nod : 0≤1-(s m:ℝ)/n := sub_nonneg.mpr ((div_le_one np).mpr sn)
  have non : 1-(s m:ℝ)/n ≤1 := sub_le_self _ (by positivity)
  have ll : l/nLog m ≤ 1 := (div_le_one hl).mpr (log_le_log (by positivity) (by dsimp [nVal]; linarith))
  refine ⟨?_,nod,non,div_nonneg lp hl.le,ll⟩
  change d*(2*(last m/(n*nLog m))) ≤ (1-(s m:ℝ)/n)*(l/nLog m)
  have eq1 : d*(2*(last m/(n*nLog m)))=d*(2*last m)/(n*nLog m) := by ring
  have eq2 : (1-(s m:ℝ)/n)*(l/nLog m)=(n-(s m:ℝ))*l/(n*nLog m) := by field_simp [np.ne',hl.ne']
  rw [eq1,eq2]
  exact (div_le_div_iff_of_pos_right (mul_pos np hl)).mpr drop

theorem head_log_scale {s : ℕ → ℕ} (hs : terminalChoice s) :
    Tendsto (fun m => log (1+(s m:ℝ))/nLog m) atTop (𝓝 1) := by
  obtain ⟨e,ev⟩ := squeezed_head hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds _ (ev.mono fun _ v => v.2.2.2.2)
  filter_upwards [ev] with m h
  exact h.1.trans ((mul_le_of_le_one_left h.2.2.2.1 h.2.2.1))

theorem head_sublinear {s : ℕ → ℕ} (hs : terminalChoice s) :
    Tendsto (fun m => (s m:ℝ)/nVal m) atTop (𝓝 0) := by
  obtain ⟨e,ev⟩ := squeezed_head hs
  have z := (tendsto_const_nhds (x:=(1:ℝ))).sub e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using z)
    (Eventually.of_forall (fun m => div_nonneg (Nat.cast_nonneg _) (npos m).le)) _
  filter_upwards [ev] with m h
  have t := h.1.trans (mul_le_of_le_one_right h.2.1 h.2.2.2.2)
  linarith only [t]

end HeavyJump
