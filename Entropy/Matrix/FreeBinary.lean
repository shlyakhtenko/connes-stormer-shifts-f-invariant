import Entropy.Matrix.BinaryShiftIdentity
namespace Entropy
open MeasureTheory Matrix
open scoped NNReal ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] vpGroup vpSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Corollary 1.3a, for the two shifts constructed in Theorem 1.2a. -/
theorem free_binary_classification (hrank : 1 < Fintype.card ι)
    (D : Density (Fin 2)) (E : Density (Fin 2)) (hd : D.matrix.PosDef) (he : E.matrix.PosDef) :
    ∃ (ν : Measure (Fin 2)) (_hν : IsProbabilityMeasure ν)
      (η : Measure (Fin 2)) (_hη : IsProbabilityMeasure η),
    (∀ i, ν.real {i} = weights D i) ∧ (∀ i, η.real {i} = weights E i) ∧
    let p := matrixProductState ν (FreeGroup ι)
    let q := matrixProductState η (FreeGroup ι)
    let V := stateCentralizer (shiftClosure ν (FreeGroup ι)) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η (FreeGroup ι)) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∃ (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : (FreeGroup ι) →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      presentedAction ν (FreeGroup ι) α ∧ presentedAction η (FreeGroup ι) β ∧
      (ShiftConjugate α μ β τ ↔ ratioGroup D hd = ratioGroup E he) := by
  obtain ⟨ν,hν,η,hη,hw,hz,U,T,α,β,hU,hT,ha,hb,hα,hβ,hr⟩ :=
    free_group_rigidity hrank D E hd he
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
