import Entropy.Matrix.BlockJoins
import Entropy.Matrix.Bernoulli

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Matrix
variable {G I : Type} [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]

theorem block_marginal (A : Finset G) (q : I → ℝ) (hq : ∑ i, q i = 1)
    (g : Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : H) (hv : ‖v‖ = 1)
    (hp : ∀ i k : Config A I, ⟪v,g (single i k 1) v⟫_ℂ =
        if i = k then ∏ t : A, (q (i t) : ℂ) else 0) :
    vonEntropy (vectorDensity g v hv) = size A * spectralSum q := by
  refine Eq.trans (entropy_of_charpoly _ _ ?_) (word_mass_entropy q hq A)
  congr 1
  ext i k
  change ⟪v,g (single k i 1) v⟫_ℂ = _
  rw [hp]
  by_cases h : i = k
  · subst k
    simp
  simp [h,Ne.symm h]

end
end Entropy
