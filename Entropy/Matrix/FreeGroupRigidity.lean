import Entropy.Matrix.FreeLifting
import Entropy.Matrix.DensityRatio

namespace Entropy
open MeasureTheory Matrix
open scoped NNReal ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] vpGroup vpSpace
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  {ι : Type} [DecidableEq ι] [Fintype ι]


/-- Theorem 1.2a. The actions and their spatial implementations are constructed
before the conjugacy is quantified. The first unitary in liftedShifts extends
the given conjugacy. The diagonal correction intertwines the full actions. -/
theorem free_group_rigidity (hrank : 1 < Fintype.card ι)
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
    ∃ (U : FreeGroup ι →* (p.GNS ≃ₗᵢ[ℂ] p.GNS))
      (T : FreeGroup ι →* (q.GNS ≃ₗᵢ[ℂ] q.GNS))
      (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : (FreeGroup ι) →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      implementsProductShift ν (FreeGroup ι) U ∧ implementsProductShift η (FreeGroup ι) T ∧
      (∀ g (a : V.toStarSubalgebra), (α g a : V.toStarSubalgebra).val =
        (U g).conjStarAlgEquiv a.val) ∧
      (∀ g (a : W.toStarSubalgebra), (β g a : W.toStarSubalgebra).val =
        (T g).conjStarAlgEquiv a.val) ∧
      presentedAction ν (FreeGroup ι) α ∧ presentedAction η (FreeGroup ι) β ∧
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      ratioGroup D hd = ratioGroup E he ∧ liftedShifts ν η (ratioGroup E he) U T θ := by
  obtain ⟨ν,hν,hw⟩ := finite_site_law (weights D) (fun i => hd.eigenvalues_pos i) (weights_sum D)
  obtain ⟨η,hη,hz⟩ := finite_site_law (weights E) (fun i => he.eigenvalues_pos i) (weights_sum E)
  letI := hν
  letI := hη
  have hn (i) : 0 < ν.real {i} := by rw [hw]; exact hd.eigenvalues_pos i
  have hk (i) : 0 < η.real {i} := by rw [hz]; exact he.eigenvalues_pos i
  obtain ⟨U,hU⟩ := product_implementation (G := FreeGroup ι) ν
  obtain ⟨T,hT⟩ := product_implementation (G := FreeGroup ι) η
  obtain ⟨α,hα,hα'⟩ := implemented_presentation ν hn U hU
  obtain ⟨β,hβ,hβ'⟩ := implemented_presentation η hk T hT
  refine ⟨ν,hν,η,hη,hw,hz,U,T,α,β,hU,hT,hα',hβ',hα,hβ,?_⟩
  intro θ hθ heq
  rw [← mass_ratio_density D hd ν hn hw,← mass_ratio_density E he η hk hz]
  apply free_shift_lifting ν η hrank hn hk U T hU hT θ hθ
  intro i a
  refine ⟨α i a,(hα' i a).symm,?_⟩
  exact (hβ' i (θ a)).symm.trans (congrArg Subtype.val (heq i a).symm)
end
end Entropy
