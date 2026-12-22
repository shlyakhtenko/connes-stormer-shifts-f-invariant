import Entropy.Matrix.ConcreteShiftModel
namespace Entropy
open MeasureTheory Matrix
open scoped NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [Group G] [DecidableEq G] [Infinite G]

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J] (μ : Measure J) [IsProbabilityMeasure μ]

def liftedShifts (B : Subgroup ℝ≥0ˣ)
    (U : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS))
    (V : G →* ((matrixProductState μ G).GNS ≃ₗᵢ[ℂ] (matrixProductState μ G).GNS))
    (θ : (stateCentralizer (shiftClosure ν G) (cyclicVector (matrixProductState ν G))).toStarSubalgebra
      ≃⋆ₐ[ℂ] (stateCentralizer (shiftClosure μ G) (cyclicVector (matrixProductState μ G))).toStarSubalgebra) :=
  let p := matrixProductState ν G
  let q := matrixProductState μ G
  let ξ := cyclicVector p
  let η := cyclicVector q
  let M := shiftClosure ν G
  let N := shiftClosure μ G
  ∃ (W : p.GNS ≃ₗᵢ[ℂ] q.GNS) (χ : G →* (B →* Circle)) (D : q.GNS ≃ₗᵢ[ℂ] q.GNS),
    W ξ = η ∧ (∀ a, a ∈ M ↔ W.conjStarAlgEquiv a ∈ N) ∧
    (∀ a : (stateCentralizer M ξ).toStarSubalgebra, W.conjStarAlgEquiv a.val = (θ a).val) ∧
    phaseIntertwines (ratioInclusion B) U V W (fun i g => χ i g) M ξ ∧
    D η = η ∧ (∀ a, a ∈ N ↔ D.conjStarAlgEquiv a ∈ N) ∧
    (∃ (F : G → Matrix J J ℂ →⋆ₐ[ℂ] (q.GNS →L[ℂ] q.GNS)) (r : J → B),
      (∀ g X, ∃ a : siteClosure (T := waveAlgebra (G → J)) waveSite,
        a.val = waveSite g X ∧ F g X = q.gnsStarAlgHom a) ∧
      (∀ i a b, stateEigen N η (ratioInclusion B (r a / r b)) (siteUnit (F i) a b)) ∧
      ∀ i a b, D.conjStarAlgEquiv (siteUnit (F i) a b) =
        (χ i (r a / r b) : ℂ) • siteUnit (F i) a b) ∧
    (∀ a, a ∈ M ↔ (W.trans D).conjStarAlgEquiv a ∈ N) ∧
    ∀ i x, V i (D (W x)) = D (W (U i x))

theorem matrix_lifting (hν : ∀ i, 0 < ν.real {i}) (hμ : ∀ i, 0 < μ.real {i})
    (hr : massRatioGroup ν hν = massRatioGroup μ hμ)
    (U : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS))
    (V : G →* ((matrixProductState μ G).GNS ≃ₗᵢ[ℂ] (matrixProductState μ G).GNS))
    (hU : implementsProductShift ν G U) (hV : implementsProductShift μ G V) :
    let ξ := cyclicVector (matrixProductState ν G)
    let η := cyclicVector (matrixProductState μ G)
    let M := shiftClosure ν G
    let N := shiftClosure μ G
    ∀ θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra,
      (∀ a, vecForm η (θ a).val = vecForm ξ a.val) →
      (∀ i (a : (stateCentralizer M ξ).toStarSubalgebra),
        centralGraph _ _ θ ((U i).conjStarAlgEquiv a.val) ((V i).conjStarAlgEquiv (θ a).val)) →
      (∀ g : massRatioGroup μ hμ, matchedCorner M ξ N η θ (g.val.val : ℝ)) →
      liftedShifts ν μ (massRatioGroup μ hμ) U V θ := by
  intro ξ η M N θ hφ he h
  obtain ⟨A,_⟩ := concrete_shift_model ν hν hr U hU
  obtain ⟨B,hB⟩ := concrete_shift_model μ hμ rfl V hV
  obtain ⟨W,χ,D,hw,hm,hθ,ht,hd,hn,hc,hf,hg⟩ :=
    model_extension A B (ratio_injective _) (ratio_positive _) θ hφ he h
  exact ⟨W,χ,D,hw,hm,hθ,ht,hd,hn,⟨B.F,B.p,hB,B.eigen,hc⟩,hf,hg⟩

end
end Entropy
