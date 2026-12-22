import Entropy.Matrix.ShiftImplementer
import Entropy.Matrix.JointExtension

namespace Entropy
open Matrix Filter
noncomputable section
set_option maxHeartbeats 1200000
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [Infinite G] [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)

variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem coupling_local_implementer (s : SiteUnits G I T)
    (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)
    (β : G → T ≃⋆ₐ[ℂ] T)
    (hs : ∀ g a i k, s.unit (g*a) i k = β g (s.unit a i k))
    (U : G → H ≃ₗᵢ[ℂ] H) (hf : ∀ g, U g ξ = ξ)
    (hu : ∀ g a, (U g).conjStarAlgEquiv (π a) = π (β g a))
    (hn : ∀ g a, a ∈ normalClosure π ↔ (U g).conjStarAlgEquiv a ∈ normalClosure π)
    (A : Finset G) (t : Config A I → Config A I → ℝ)
    (he : ∀ i k, stateEigen (normalClosure π) ξ (t i k) (π (j A (single i k 1))))

    (ρ : T →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L) (X : NormalRealization π ρ ξ Ω)
    (W : G → L →L[ℂ] L) (hw : ∀ g, W g Ω = Ω)
    (hwρ : ∀ g b v, W g (ρ b v) = ρ (β g b) (W g v))
    (Y : Matrix (Config A I) (Config A I) ℂ) (g : G) :
    let x := normalInclusion π (j A Y)
    ∃ u : (normalClosure π).toStarSubalgebra, u.val ∈ unitary (H →L[ℂ] H) ∧
      u.val ∈ stateCentralizer (normalClosure π) ξ ∧
      W g (X.act x Ω) = X.act (u*x*star u) Ω := by
  intro x
  obtain ⟨u,hc,hunit,hu'⟩ := local_shift_implementer π ξ j s hj β hs U hf hu hn A t he g
  let a : (normalClosure π).toStarSubalgebra :=
    ⟨u,((stateCentralizer_iff _ _ _).mp hc).1⟩
  have e : a*x*star a = normalInclusion π (β g (j A Y)) := Subtype.ext (hu' Y)
  refine ⟨a,hunit,hc,?_⟩
  rw [e,X.local_eq]
  rw [X.local_eq,hwρ,hw]

end
end Entropy
