import Entropy.Matrix.DensityProduct
import Entropy.Matrix.AbelianValue

namespace Entropy
open MeasureTheory Matrix Unitary
open scoped InnerProductSpace ComplexOrder
noncomputable section
attribute [local instance] vpGroup vpSpace labelShift
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  (ι : Type) [DecidableEq ι] [Fintype ι] (D : Density I)

theorem density_shift_recovery (hd : D.matrix.PosDef) :
    ∃ (ν : Measure I) (_hν : IsProbabilityMeasure ν),
    let N := shiftClosure ν (FreeGroup ι)
    let p := matrixProductState ν (FreeGroup ι)
    let ξ := cyclicVector p
    let V := stateCentralizer N ξ
    let ψ := fun a : N.toStarSubalgebra => ⟪ξ,a.val ξ⟫_ℂ
    let τ := fun a : V.toStarSubalgebra => ⟪ξ,a.val ξ⟫_ℂ
    let μ := labelMeasure pointLaw ι
    let δ := inducedAction (label_preserving (ι := ι) pointLaw)
    ∃ (S : TensorSystem (FreeGroup ι) (infiniteMatrixAlgebra (FreeGroup ι) I))
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (α : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))
      (β : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (m : ModularModel (vnData N) p.GNS),
      (∀ A : Finset (FreeGroup ι), ∀ X : FreeGroup ι → Matrix I I ℂ,
        productFunctional ν (FreeGroup ι) (A.noncommProd (fun g => S.site g (b (X g)))
          (fun i _ j _ hij => S.commute i j hij _ _)) =
        ∏ g ∈ A, (D.matrix * X g).trace) ∧
      Generating (concretePredual N) S α (shiftInclusion ν (FreeGroup ι)) ∧
      m.ξ = ξ ∧ (∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x) ∧
      Nonempty (CentralizerAction α ψ β τ) ∧
      (∃ c : CenterRestriction (modularPair m) (concretePredual N) α
          (probabilityPair μ) (functionPredual μ) δ,
        normalizedActionValue (modularPair m) (concretePredual N) α
          (probabilityPair μ) (functionPredual μ) δ c = some (vonEntropy D : EReal)) ∧
      abelianInvariant β τ = (vonEntropy D : EReal) ∧
      ∃ Q : OrbitPartition β I, generatesMASA β τ Q ∧ orbitRate β τ Q = (vonEntropy D : EReal) := by
  obtain ⟨ν,hν,hw⟩ := finite_site_law (weights D) (fun i => hd.eigenvalues_pos i) (weights_sum D)
  letI := hν
  have hp (i : I) : 0 < ν.real {i} := (hw i).symm ▸ (show 0 < weights D i from hd.eigenvalues_pos i)
  have he : spectralSum (fun i => ν.real {i}) = vonEntropy D := congrArg spectralSum (funext hw)
  obtain ⟨S,b,φ,β,hb,_,⟨Q,_,hQ,hq⟩,hv,α,m,hc,hg,hξ,ha,_,c,hn⟩ :=
    simultaneous_shift_values ν ι hp
  let u := conjStarAlgAut ℂ (Matrix I I ℂ) (eigenRotation D)
  refine ⟨ν,hν,S,u.trans b,α,β,m,density_product_state D ν hw S b hb,hg,hξ,ha,hc,
    ⟨c,?_⟩,?_,Q,hQ,?_⟩
  · rw [← he]
    exact hn
  · rw [← he]
    exact hv
  · rw [← he]
    exact hq

end
end Entropy
