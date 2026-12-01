import EqualUnique
import JumpHeadScale

open Real Finset Filter
noncomputable section
namespace HeavyJump
open Research.EqualUnique WeightedBroom.Marked

theorem initial_score {m s : ℕ} (hs : 1≤s) (hsm : s≤m) :
    broomScore m s 1=log 2*Broom.HeadSize.paperBroomIndex (m+1) (s+1) := by
  let b:=m-s
  let k:=s-1
  have S : b+(k+1)=m := by dsimp [b,k]; omega
  have K : k+1=s := by dsimp [k]; omega
  have eq := canonical_score (⟨1,zero_lt_one⟩:WeightedBroom.Weight) b k
  have ep := score_eq_paper b k
  have erased : (form b k).J = (canonical b k).J 1 := by
    rw [Broom.Tree.J,Tree.J,(erase_pieces _).1,(erase_pieces _).2]
  rw [←erased,ep] at eq
  simpa only [S,K,show b+s=m by dsimp [b]; omega,show b+k+2=m+1 by omega,show k+2=s+1 by omega,broomScore] using eq.symm

theorem initial_win_iff {m s : ℕ} (hs : 1≤s) (hsm : s≤m) :
    wins m s 1 ↔ Broom.HeadSize.IsPaperOptimalHead (m+1) (s+1) := by
  have pos := log_pos (by norm_num : (1:ℝ)<2)
  constructor
  · intro w; refine ⟨by omega,by omega,?_⟩
    intro j hj hjm
    have comp:=w.2.2 (j-1) (by omega) (by omega)
    rw [initial_score hs hsm,initial_score (by omega) (by omega),show j-1+1=j by omega] at comp
    exact (mul_le_mul_left pos).mp comp
  · intro o; refine ⟨hs,hsm,?_⟩
    intro j hj hjm
    rw [initial_score hs hsm,initial_score hj hjm]
    exact mul_le_mul_of_nonneg_left (o.2.2 (j+1) (by omega) (by omega)) pos.le

theorem initial_winner_unique {m i j : ℕ} (hi : wins m i 1) (hj : wins m j 1) : i=j := by
  have hi1 := hi.1; have hi2 := hi.2.1
  have eq := (Broom.HeadSize.paper_optimum_existsUnique (by omega : 2≤m+1)).unique
    ((initial_win_iff hi.1 hi.2.1).mp hi) ((initial_win_iff hj.1 hj.2.1).mp hj)
  omega

theorem fixed_head_eventually_absent (s : ℕ) (hp : 2≤s) :
    ∀ᶠ m : ℕ in atTop, ∀ w : ℝ, 1≤w → ¬wins m s w := by
  classical
  let j (m : ℕ) := if h : 4≤m then Classical.choose (last_spec h).2.2 else 0
  have spec {m : ℕ} (hm : 4≤m) : 2≤j m ∧ wins m (j m) (last m) := by
    dsimp [j]; rw [dif_pos hm]; exact Classical.choose_spec (last_spec hm).2.2
  have choice : terminalChoice j := (eventually_ge_atTop 4).mono (fun _ hm => spec hm)
  filter_upwards [eventually_ge_atTop 4,(terminal_head_atTop choice).eventually_gt_atTop ((s:ℝ)+1)] with m hm big
  have b : s+1<j m := by exact_mod_cast big
  have term := last_spec hm
  have best := (spec hm).2
  intro w hw won
  rcases lt_trichotomy w (last m) with lower|same|upper
  · have h := HeavyMono.optimal_head_antitone won.1 won.2.1 best.1 best.2.1 hw lower won.2.2 best.2.2
    omega
  · subst w; have h := winners_adjacent term.1 won best hp (by omega); omega
  · exact (not_lt_of_ge (won.2.2 1 (by omega) term.2.1.2.1)) (after_terminal term.2.1 term.1 upper hp won.2.1)
end HeavyJump
