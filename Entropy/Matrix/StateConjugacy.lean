import Entropy.Matrix.StateNormal
import Entropy.Matrix.StateChannels

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  (s : FaithfulNormalState M) (t : FaithfulNormalState N)

  (θ : vnData M ≃⋆ₐ[ℂ] vnData N)
  {ι : Type} [DecidableEq ι] [Fintype ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (β : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))

theorem state_normalized_conjugacy
    (hφ : ∀ a, t.ρ (θ a) = s.ρ a)
    (he : ∀ g a, θ (α g a) = β g (θ a)) :
    actionValue (modularPair s.model) (concretePredual M) α =
      actionValue (modularPair t.model) (concretePredual N) β ∧
    ∀ {Z : AlgebraData} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      {z : VectorPairing Z L} {l : StrongDual ℂ W ≃ₗᵢ[ℂ] Z}
      {γ : FreeGroup ι →* (Z ≃⋆ₐ[ℂ] Z)}
      (c : CenterRestriction (modularPair s.model) (concretePredual M) α z l γ),
      ∃ c' : CenterRestriction (modularPair t.model) (concretePredual N) β z l γ,
        normalizedActionValue (modularPair s.model) (concretePredual M) α z l γ c =
        normalizedActionValue (modularPair t.model) (concretePredual N) β z l γ c' := by
  have hn := state_iso_normal s t θ hφ
  have hi := state_iso_normal t s θ.symm fun b =>
    (hφ (θ.symm b)).symm.trans (congrArg t.ρ (θ.apply_symm_apply b))
  have hp := state_pair_transport s t θ hφ
  refine ⟨conjugate_action_value θ he hn hi hp,?_⟩
  intro Z L _ _ W _ _ z l γ c
  exact ⟨_,conjugate_normalized θ he hn hi hp c⟩

theorem state_value_unique
    (hp : ∀ g a, s.ρ (α g a) = s.ρ a) {x : EReal}
    (hx : realizesValue (modularPair s.model) (concretePredual M) α x) :
    actionValue (modularPair s.model) (concretePredual M) α = some x :=
  actionValue_eq _ _ α (fun g => state_pair_transport s s (α g) (hp g))
    (modular_symmetry s.model) (modular_normal s.model _ s.model_normal) hx

end
end Entropy
