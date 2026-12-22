import Entropy.Matrix.EigenAction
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
  (ξ : H) (η : K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
  {ι : Type} [DecidableEq ι] [Fintype ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (β : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))

theorem eigen_span_transport (h : eigenSpanState M ξ)
    (hk : DenseRange (fun b : N.toStarSubalgebra => b.val η))
    (hs : ∀ a, vecForm η (θ a).val = vecForm ξ a.val) :
    eigenSpanState N η := by
  obtain ⟨U,hξ,hu⟩ := state_implementer ξ η θ (eigen_cyclic M ξ h.2) hk hs
  refine ⟨by rw [← hξ,U.inner_map_map,h.1],?_⟩
  have hy := U.surjective.denseRange.comp h.2.denseRange_val U.continuous
  refine Dense.mono ?_ hy
  rintro _ ⟨⟨v,hv⟩,rfl⟩
  change U v ∈ Submodule.span ℂ (eigenVectors N η)
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem v hv =>
    obtain ⟨e,d,hd,he,rfl⟩ := hv
    let a : M.toStarSubalgebra := ⟨e,he.1⟩
    apply Submodule.subset_span
    refine ⟨(θ a).val,d,hd,⟨(θ a).property,?_⟩,(hu a ξ).trans (by rw [hξ])⟩
    intro b hb
    obtain ⟨u,hu⟩ := θ.surjective ⟨b,hb⟩
    have h' : (θ u).val = b := congrArg Subtype.val hu
    rw [← h']
    have h₁ := hs (a*u)
    have h₂ := hs (u*a)
    rw [map_mul] at h₁ h₂
    exact h₁.trans ((he.2 u.val u.property).trans (congrArg (((d^2 : ℝ) : ℂ) * ·) h₂.symm))

theorem eigen_normalized_conjugacy (h : eigenSpanState M ξ)
    (hk : DenseRange (fun b : N.toStarSubalgebra => b.val η))
    (hs : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (he : ∀ g a, θ (α g a) = β g (θ a)) :
    let m := eigenModel M ξ h
    let n := eigenModel N η (eigen_span_transport ξ η θ h hk hs)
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
  have hm : realizesEigenState M ξ m := eigen_model_spec M ξ h
  have hn : realizesEigenState N η n := eigen_model_spec N η _
  exact spectral_conjugacy m n θ α β hm.2.1 hn.2.1 hm.2.2 hn.2.2
    (by rw [hm.1,hn.1]; exact hs) he

end
end Entropy
