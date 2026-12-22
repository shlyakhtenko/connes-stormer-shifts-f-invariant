import Entropy.Matrix.BoundedCommutant
import Entropy.Matrix.OrbitTransport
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
  [Nontrivial H] [Nontrivial K] (ξ : H) (η : K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
  {ι : Type} [DecidableEq ι] [Fintype ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (β : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))

  (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)
  (hd : DenseRange (fun b : N.toStarSubalgebra => b.val η))
  (ht : ∀ b ∈ N, b η = 0 → b = 0)
  (hx : ⟪ξ,ξ⟫_ℂ = 1) (hy : ⟪η,η⟫_ℂ = 1)

theorem polar_normalized_conjugacy
    (hφ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (he : ∀ g a, θ (α g a) = β g (θ a)) :
    let m := polarModel M ξ hc hs hx
    let n := polarModel N η hd ht hy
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
  intro m n
  obtain ⟨U,hξ,hu,hj⟩ := state_polar_implementer ξ η θ hc hs hd ht hφ
  have hm : m.ξ = ξ ∧ (∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x) ∧
      m.J = polarJ (orbitStandard M ξ hc hs) := polar_model_spec M ξ hc hs hx
  have hk : n.ξ = η ∧ (∀ (a : N.toStarSubalgebra) x, n.act a x = a.val x) ∧
      n.J = polarJ (orbitStandard N η hd ht) := polar_model_spec N η hd ht hy
  have hn := implementer_normal θ U hu
  have hi := implementer_normal θ.symm U.symm (by
    intro b y
    apply U.injective
    rw [U.apply_symm_apply,hu,θ.apply_symm_apply,U.apply_symm_apply])
  have hp := modular_transport m n θ U.toLinearEquiv.toLinearMap U.inner_map_map
    (by change U m.ξ = n.ξ; rw [hm.1,hk.1,hξ])
    (by intro x; change U (m.J x) = n.J (U x); rw [hm.2.2,hk.2.2]; exact hj x)
    (by
      intro a x
      change U (m.act a x) = n.act (θ a) (U x)
      erw [hm.2.1,hk.2.1]
      exact hu a x)
  refine ⟨conjugate_action_value θ he hn hi hp,?_⟩
  intro Z L _ _ W _ _ z l γ c
  exact ⟨_,conjugate_normalized θ he hn hi hp c⟩

end
end Entropy
