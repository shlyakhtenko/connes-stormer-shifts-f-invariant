import Entropy.Matrix.DensityProduct
import Entropy.Matrix.BinaryState
import Entropy.Matrix.SpectralGeneration

namespace Entropy
open MeasureTheory Matrix Unitary
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  (G : Type) [Group G] [DecidableEq G]

/-- Two charts on one product. The two centralizer actions agree on the nose. -/
def CommonShift (D E : Density I) : Prop :=
  ∃ (ν : Measure I) (_hν : IsProbabilityMeasure ν),
    let p := matrixProductState ν G
    let N := shiftClosure ν G
    let V := stateCentralizer N (cyclicVector p)
    ∃ (S : TensorSystem G (infiniteMatrixAlgebra G I))
      (b c : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (α : G →* (vnData N ≃⋆ₐ[ℂ] vnData N))
      (β : G →* (vnData V ≃⋆ₐ[ℂ] vnData V)),
      (∀ i, 0 < ν.real {i}) ∧
      Generating (concretePredual N) S α (shiftInclusion ν G) ∧
      (∀ g (x : V.toStarSubalgebra) (y : N.toStarSubalgebra),
        x.val = y.val → (β g x).val = (α g y).val) ∧
      (∀ A : Finset G, ∀ X : G → Matrix I I ℂ,
        productFunctional ν G (A.noncommProd (fun g => S.site g (b (X g)))
          (fun i _ j _ hij => S.commute i j hij _ _)) =
        ∏ g ∈ A, (D.matrix * X g).trace) ∧
      (∀ A : Finset G, ∀ X : G → Matrix I I ℂ,
        productFunctional ν G (A.noncommProd (fun g => S.site g (c (X g)))
          (fun i _ j _ hij => S.commute i j hij _ _)) =
        ∏ g ∈ A, (E.matrix * X g).trace)

theorem common_product_shift (D E : Density I) (hd : D.matrix.PosDef)
    (θ : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix I I ℂ)
    (hθ : ∀ X, (E.matrix * θ X).trace = (D.matrix * X).trace) :
    CommonShift G D E := by
  obtain ⟨ν,hν,hq⟩ := finite_site_law (weights D) (fun i => hd.eigenvalues_pos i) (weights_sum D)
  letI := hν
  obtain ⟨S,⟨b,hb⟩,hs⟩ := infinite_matrix_shift G I
  obtain ⟨U,hf,hu,hN⟩ := matrix_product_normal_shift ν G
  obtain ⟨ξ,_,hcyc,hw⟩ := matrix_product_cyclic ν G
  let N := shiftClosure ν G
  let p := matrixProductState ν G
  let V := stateCentralizer N (cyclicVector p)
  have hV (g : G) (a : p.GNS →L[ℂ] p.GNS) : a ∈ V ↔ (U g).conjStarAlgEquiv a ∈ V :=
    centralizer_covariant (cyclicVector p) N (U g) (hf g) (hN g) a
  let α := vnAction N U hN
  let β := vnAction V U hV
  let u := (conjStarAlgAut ℂ (Matrix I I ℂ) (eigenRotation D)).trans b
  have h1 : p 1 = 1 := productFunctional_one ν G
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg p h
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  refine ⟨ν,hν,S,u,θ.symm.trans u,α,β,?_,?_,?_,density_product_state D ν hq S b hb,?_⟩
  · intro i
    rw [hq]
    exact hd.eigenvalues_pos i
  · refine matrix_product_generating (M := vnData N) (concretePredual N) S α (shiftInclusion ν G)
      p.gnsStarAlgHom N.toStarSubalgebra.subtype ξ ?_ Subtype.val_injective
      (vn_normal N) hcyc (fun a => a.property) (fun _ => rfl) (productFunctional ν G) hw
      (productFunctional_one ν G) b (fun t => (ν.real {t} : ℂ)) (site_word_state ν S b hb)
    intro g x
    exact Subtype.ext ((congrArg p.gnsStarAlgHom (Subtype.ext (hs g x))).trans (hu g x).symm)
  · intro g x y h
    exact congrArg (U g).conjStarAlgEquiv h
  · intro A X
    refine (density_product_state D ν hq S b hb A (fun g => θ.symm (X g))).trans ?_
    apply Finset.prod_congr rfl
    intro g _
    rw [← hθ,θ.apply_symm_apply]

theorem binary_common_shift (D E : Density (Fin 2)) (hd : D.matrix.PosDef) (he : E.matrix.PosDef)
    (h : ratioGroup D hd = ratioGroup E he) : CommonShift G D E := by
  obtain ⟨θ,hθ⟩ := binary_state_equiv D E hd he h
  exact common_product_shift G D E hd θ hθ

end
end Entropy
