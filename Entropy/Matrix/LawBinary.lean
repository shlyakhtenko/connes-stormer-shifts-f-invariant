import Entropy.Matrix.LawRigidity
import Entropy.Matrix.BinaryShiftIdentity
namespace Entropy
open MeasureTheory Matrix
open scoped NNReal ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] vpGroup vpSpace

variable {G : Type} [Group G] [DecidableEq G] [Countable G] [Infinite G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableMul₂ G] [MeasurableInv G]

/-- Corollary 1.3 with the same external law as Theorem 1.2. -/
theorem law_binary_classification (law : GaboriauLyonsInput G)
    (D : Density (Fin 2)) (E : Density (Fin 2)) (hd : D.matrix.PosDef) (he : E.matrix.PosDef) :
    ∃ (ν : Measure (Fin 2)) (_hν : IsProbabilityMeasure ν)
      (η : Measure (Fin 2)) (_hη : IsProbabilityMeasure η),
    (∀ i, ν.real {i} = weights D i) ∧ (∀ i, η.real {i} = weights E i) ∧
    let p := matrixProductState ν G
    let q := matrixProductState η G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η G) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∃ (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : G →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      presentedAction ν G α ∧ presentedAction η G β ∧
      ((∃ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ g x, β g (θ x) = θ (α g x)) ∧
        ∀ x, τ (θ x) = μ x) ↔ ratioGroup D hd = ratioGroup E he) := by
  obtain ⟨ν,hν,η,hη,hw,hz,U,T,α,β,hU,hT,ha,hb,hα,hβ,hr⟩ :=
    law_group_rigidity law D E hd he
  refine ⟨ν,hν,η,hη,hw,hz,α,β,hα,hβ,?_,?_⟩
  · rintro ⟨θ,heq,ht⟩
    exact (hr θ ht (fun g a => (heq g a).symm)).1
  intro h
  have e := binary_law_eq D E hd he ν η hw hz h
  subst η
  have eu := product_implementation_unique ν hU hT
  subst T
  refine ⟨StarAlgEquiv.refl,?_,fun _ => rfl⟩
  intro g a
  exact Subtype.ext ((hb g a).trans (ha g a).symm)
end
end Entropy
