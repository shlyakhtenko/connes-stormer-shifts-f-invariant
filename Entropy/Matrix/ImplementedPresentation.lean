import Entropy.Matrix.PresentedAction
namespace Entropy
open MeasureTheory Matrix
open scoped NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [Group G] [DecidableEq G] [Infinite G]

omit [Infinite G] in
theorem implemented_presentation (hν : ∀ i, 0 < ν.real {i})
    (U : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS))
    (hU : implementsProductShift ν G U) :
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector (matrixProductState ν G))
    ∃ α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V), presentedAction ν G α ∧
      ∀ g (a : V.toStarSubalgebra), (α g a : V.toStarSubalgebra).val =
        (U g).conjStarAlgEquiv a.val := by
  intro V
  obtain ⟨S,b,φ,α,m,r,z,hα,h⟩ := implemented_marginal ν G hν U hU
  exact ⟨α,⟨S,b,φ,m,r,z,h⟩,hα⟩

end
end Entropy
