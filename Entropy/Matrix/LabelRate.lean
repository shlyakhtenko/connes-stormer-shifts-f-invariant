import Entropy.Tree.ConditionalLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Entropy
open FreeGroup Finset Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {d : Finset (FreeGroup ι) → ℝ}

theorem label_rate_of_limit (hs : Submodular d)
    (hi : ∀ g U, d (leftSet g U) = d U) {t : ℝ}
    (h : Tendsto d atTop (𝓝 (Real.log t))) :
    f d = (↑((1 - (Fintype.card ι : ℝ)) * Real.log t) : EReal) := by
  apply tendsto_nhds_unique (ball_limit hs (fun i => hi (of i)))
  apply EReal.tendsto_coe.mpr
  have h₁ := (h.comp balls_top).const_mul (1 - 2 * (Fintype.card ι : ℝ))
  have h₂ := tendsto_finsetSum univ (fun i _ => h.comp (expanded_top i))
  have e : (1 - 2 * (Fintype.card ι : ℝ)) * Real.log t + ∑ _i : ι, Real.log t =
      (1 - (Fintype.card ι : ℝ)) * Real.log t := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [← e]
  exact h₁.add h₂
end
end Entropy
