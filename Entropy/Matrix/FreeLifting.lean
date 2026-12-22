import Entropy.Matrix.ShiftRatio
import Entropy.Matrix.AllMatching
import Entropy.Matrix.ImplementedPresentation
namespace Entropy
open MeasureTheory Matrix MulOpposite
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] vpGroup vpSpace
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J] (η : Measure J) [IsProbabilityMeasure η]
  {ι : Type} [DecidableEq ι] [Fintype ι]

open scoped NNReal


theorem free_shift_lifting (hrank : 1 < Fintype.card ι)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let G := FreeGroup ι
    let p := matrixProductState ν G
    let q := matrixProductState η G
    let ξ := cyclicVector p
    let ζ := cyclicVector q
    let M := shiftClosure ν G
    let N := shiftClosure η G
    let A := stateCentralizer M ξ
    let B := stateCentralizer N ζ
    ∀ (U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS)) (V : G →* (q.GNS ≃ₗᵢ[ℂ] q.GNS)),
      implementsProductShift ν G U → implementsProductShift η G V →
    ∀ θ : A.toStarSubalgebra ≃⋆ₐ[ℂ] B.toStarSubalgebra,
      (∀ a, vecForm ζ (θ a).val = vecForm ξ a.val) →
      (∀ i (a : A.toStarSubalgebra), centralGraph A B θ
        ((U i).conjStarAlgEquiv a.val) ((V i).conjStarAlgEquiv (θ a).val)) →
      massRatioGroup ν hν = massRatioGroup η hη ∧ liftedShifts ν η (massRatioGroup η hη) U V θ := by
  intro G p q ξ ζ M N A B U V hU hV θ hφ he
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  letI : Infinite (FreeGroup ι) := free_rank_infinite ι
  obtain ⟨α,hα,hα'⟩ := implemented_presentation ν hν U hU
  obtain ⟨β,hβ,hβ'⟩ := implemented_presentation η hη V hV
  have hθ (i : G) (a : A.toStarSubalgebra) : θ (α i a) = β i (θ a) := by
    obtain ⟨u,hu,hv⟩ := he i a
    have e : (α i a : A.toStarSubalgebra) = u := Subtype.ext ((hα' i a).trans hu)
    exact (congrArg θ e).trans (Subtype.ext (hv.symm.trans (hβ' i (θ a)).symm))
  have hr := shift_ratio_eq ν η hrank hν hη α β hα hβ θ hφ hθ
  refine ⟨hr,matrix_lifting ν η hν hη hr U V hU hV θ hφ he ?_⟩
  intro g
  have hg : g.val ∈ massRatioGroup ν hν := by rw [hr]; exact g.property
  exact all_matching ν η hrank hν hη α β hα hβ θ hφ hθ ⟨g.val,hg⟩

end
end Entropy
