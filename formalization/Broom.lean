import Broom.Optimization
import Broom.Paper

namespace Broom

/-- Every global minimizer of normalized Shannon tree balance among trees with
the same number of unit-weight leaves (at least two) has the broom shape. -/
theorem conjecture_five (t : Tree) (ht : 2 ≤ t.leaves)
    (hmin : ∀ u : Tree, u.leaves = t.leaves → t.J ≤ u.J) : t.IsBroom :=
  abstract_broom broom_certificates t ht hmin

/-- At every size in the domain, a minimum actually exists. -/
theorem conjecture_five_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ t : Tree, t.leaves = n ∧ t.IsBroom ∧
        ∀ u : Tree, u.leaves = n → t.J ≤ u.J := by
  obtain ⟨t, ht, hm⟩ := Tree.exists_minimizer n hn
  refine ⟨t, ht, conjecture_five t (by omega) ?_, hm⟩
  intro u hu
  exact hm u (hu.trans ht)

/-- Conjecture 5 for the paper's weighted Shannon formula, at every positive
common leaf weight. The implication describes *all* minimizers. -/
theorem conjecture_five_paper (w : ℝ) (hw : 0 < w) (t : Tree) (ht : 2 ≤ t.leaves)
    (hmin : ∀ u : Tree, u.leaves = t.leaves → t.paperJ w ≤ u.paperJ w) : t.IsBroom := by
  apply conjecture_five t ht
  intro u hu
  simpa only [Tree.paperJ_eq _ hw] using hmin u hu

/-- Nonvacuity and attainment, using exactly the paper's balance formula. -/
theorem conjecture_five_paper_exists (n : ℕ) (hn : 2 ≤ n) (w : ℝ) (hw : 0 < w) :
    ∃ t : Tree, t.leaves = n ∧ t.IsBroom ∧
        ∀ u : Tree, u.leaves = n → t.paperJ w ≤ u.paperJ w := by
  obtain ⟨t, ht, hb, hm⟩ := conjecture_five_exists n hn
  refine ⟨t, ht, hb, fun u hu => ?_⟩
  simpa only [Tree.paperJ_eq _ hw] using hm u hu

end Broom
