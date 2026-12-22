import Entropy.Matrix.LawLifting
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
  {G : Type} [Group G] [DecidableEq G] [Countable G] [Infinite G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableMul₂ G] [MeasurableInv G]


/-- Theorem 1.2 with a supplied Gaboriau–Lyons law. The actions and their spatial implementations are constructed
before the conjugacy is quantified. The first unitary in liftedShifts extends
the given conjugacy. The diagonal correction intertwines the full actions. -/
theorem law_group_rigidity (law : GaboriauLyonsInput G)
    (D : Density I) (E : Density J) (hd : D.matrix.PosDef) (he : E.matrix.PosDef) :
    ∃ (ν : Measure I) (_hν : IsProbabilityMeasure ν)
      (η : Measure J) (_hη : IsProbabilityMeasure η),
    (∀ i, ν.real {i} = weights D i) ∧ (∀ i, η.real {i} = weights E i) ∧
    let p := matrixProductState ν G
    let q := matrixProductState η G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η G) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∃ (U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS))
      (T : G →* (q.GNS ≃ₗᵢ[ℂ] q.GNS))
      (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : G →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      implementsProductShift ν G U ∧ implementsProductShift η G T ∧
      (∀ g (a : V.toStarSubalgebra), (α g a : V.toStarSubalgebra).val =
        (U g).conjStarAlgEquiv a.val) ∧
      (∀ g (a : W.toStarSubalgebra), (β g a : W.toStarSubalgebra).val =
        (T g).conjStarAlgEquiv a.val) ∧
      presentedAction ν G α ∧ presentedAction η G β ∧
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      ratioGroup D hd = ratioGroup E he ∧ liftedShifts ν η (ratioGroup E he) U T θ := by
  obtain ⟨ν,hν,hw⟩ := finite_site_law (weights D) (fun i => hd.eigenvalues_pos i) (weights_sum D)
  obtain ⟨η,hη,hz⟩ := finite_site_law (weights E) (fun i => he.eigenvalues_pos i) (weights_sum E)
  letI := hν
  letI := hη
  have hn (i) : 0 < ν.real {i} := by rw [hw]; exact hd.eigenvalues_pos i
  have hk (i) : 0 < η.real {i} := by rw [hz]; exact he.eigenvalues_pos i
  obtain ⟨U,hU⟩ := product_implementation (G := G) ν
  obtain ⟨T,hT⟩ := product_implementation (G := G) η
  obtain ⟨α,hα,hα'⟩ := implemented_presentation ν hn U hU
  obtain ⟨β,hβ,hβ'⟩ := implemented_presentation η hk T hT
  refine ⟨ν,hν,η,hη,hw,hz,U,T,α,β,hU,hT,hα',hβ',hα,hβ,?_⟩
  intro θ hθ heq
  rw [← mass_ratio_density D hd ν hn hw,← mass_ratio_density E he η hk hz]
  apply law_shift_lifting ν η law hn hk U T hU hT θ hθ
  intro i a
  refine ⟨α i a,(hα' i a).symm,?_⟩
  exact (hβ' i (θ a)).symm.trans (congrArg Subtype.val (heq i a).symm)
end
end Entropy
