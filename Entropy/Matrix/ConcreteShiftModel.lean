import Entropy.Matrix.MatrixShiftModel
import Entropy.Matrix.RatioIndex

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
theorem product_implementation : ∃ U, implementsProductShift ν G U :=
  matrix_product_normal_shift ν G

theorem concrete_shift_model (hν : ∀ i, 0 < ν.real {i})
    {B : Subgroup ℝ≥0ˣ} (hB : massRatioGroup ν hν = B)
    (U : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS))
    (hU : implementsProductShift ν G U) :
    let p := matrixProductState ν G
    ∃ A : ShiftModel (ratioInclusion B) (shiftClosure ν G) (cyclicVector p) U I,
      ∀ g X, ∃ a : siteClosure (T := waveAlgebra (G → I)) waveSite,
        a.val = waveSite g X ∧ A.F g X = p.gnsStarAlgHom a := by
  intro p
  obtain ⟨S,⟨b,hb⟩,hs⟩ := infinite_matrix_shift G I
  obtain ⟨hf,hu,hn⟩ := hU
  obtain ⟨A,hA⟩ := matrix_shift_model ν hν hB S b hb U hf (by
    intro i a
    exact (hu i a).trans (congrArg p.gnsStarAlgHom (Subtype.ext (hs i a)).symm)) hn
  exact ⟨A,fun g X => ⟨S.site g (b X),hb g X,hA g X⟩⟩

end
end Entropy
