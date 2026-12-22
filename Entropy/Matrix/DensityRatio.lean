import Entropy.Matrix.ShiftRatio
import Entropy.Matrix.FiniteSiteLaw

namespace Entropy
open MeasureTheory Matrix
open scoped NNReal ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] vpGroup vpSpace
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  {ι : Type} [DecidableEq ι] [Fintype ι]

omit [Nonempty I] [MeasurableSingletonClass I] in
theorem mass_ratio_density (D : Density I) (hd : D.matrix.PosDef)
    (ν : Measure I) (hν : ∀ i, 0 < ν.real {i}) (hw : ∀ i, ν.real {i} = weights D i) :
    massRatioGroup ν hν = ratioGroup D hd := by
  have he : massUnit ν hν = eigenUnit D hd := by
    funext i
    exact Units.ext (NNReal.eq (hw i))
  rw [massRatioGroup,ratioGroup,he]

theorem density_shift_ratio (hrank : 1 < Fintype.card ι)
    (D : Density I) (E : Density J) (hd : D.matrix.PosDef) (he : E.matrix.PosDef) :
    ∃ (ν : Measure I) (_hν : IsProbabilityMeasure ν)
      (η : Measure J) (_hη : IsProbabilityMeasure η),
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
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      ratioGroup D hd = ratioGroup E he := by
  obtain ⟨ν,hν,hw⟩ := finite_site_law (weights D) (fun i => hd.eigenvalues_pos i) (weights_sum D)
  obtain ⟨η,hη,hz⟩ := finite_site_law (weights E) (fun i => he.eigenvalues_pos i) (weights_sum E)
  letI := hν
  letI := hη
  have hn (i) : 0 < ν.real {i} := by rw [hw]; exact hd.eigenvalues_pos i
  have hk (i) : 0 < η.real {i} := by rw [hz]; exact he.eigenvalues_pos i
  obtain ⟨α,hα⟩ := exists_presented_action ν (FreeGroup ι) hn
  obtain ⟨β,hβ⟩ := exists_presented_action η (FreeGroup ι) hk
  refine ⟨ν,hν,η,hη,hw,hz,α,β,hα,hβ,?_⟩
  intro θ hθ heq
  rw [← mass_ratio_density D hd ν hn hw,← mass_ratio_density E he η hk hz]
  exact shift_ratio_eq ν η hrank hn hk α β hα hβ θ hθ heq

end
end Entropy
