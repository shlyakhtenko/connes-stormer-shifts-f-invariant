import Entropy.Matrix.SpectralImplementer
import Entropy.Channel.Conjugacy

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance] vpGroup vpSpace
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  (m : ModularModel (vnData M) H) (n : ModularModel (vnData N) K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
  {ι : Type} [DecidableEq ι] [Fintype ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (β : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))

theorem spectral_conjugacy
    (ha : ∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x)
    (hb : ∀ (b : N.toStarSubalgebra) y, n.act b y = b.val y)
    (hd : Dense (Submodule.span ℂ (spectralVectors m) : Set H))
    (hk : Dense (Submodule.span ℂ (spectralVectors n) : Set K))
    (hs : ∀ a, vecForm n.ξ (θ a).val = vecForm m.ξ a.val)
    (he : ∀ g a, θ (α g a) = β g (θ a)) :
    actionValue (modularPair m) (concretePredual M) α =
      actionValue (modularPair n) (concretePredual N) β ∧
    ∀ {Z : AlgebraData} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      {z : VectorPairing Z L} {l : StrongDual ℂ W ≃ₗᵢ[ℂ] Z}
      {γ : FreeGroup ι →* (Z ≃⋆ₐ[ℂ] Z)}
      (c : CenterRestriction (modularPair m) (concretePredual M) α z l γ),
      ∃ c' : CenterRestriction (modularPair n) (concretePredual N) β z l γ,
        normalizedActionValue (modularPair m) (concretePredual M) α z l γ c =
        normalizedActionValue (modularPair n) (concretePredual N) β z l γ c' := by
  obtain ⟨U,hξ,hu,hj⟩ := spectral_implementer m ha n θ hb hd hk hs
  have hn := implementer_normal θ U hu
  have hi := implementer_normal θ.symm U.symm (by
    intro b y
    apply U.injective
    rw [U.apply_symm_apply,hu,θ.apply_symm_apply,U.apply_symm_apply])
  have hp := modular_transport m n θ U.toLinearEquiv.toLinearMap U.inner_map_map hξ hj
    (by
      intro a x
      change U (m.act a x) = n.act (θ a) (U x)
      erw [ha,hb]
      exact hu a x)
  refine ⟨conjugate_action_value θ he hn hi hp,?_⟩
  intro Z L _ _ W _ _ z l γ c
  exact ⟨_,conjugate_normalized θ he hn hi hp c⟩

end
end Entropy
