import Entropy.Matrix.FreeGroupRigidity
import Entropy.Matrix.BinaryRatio
import Entropy.Matrix.RestrictConjugacy
namespace Entropy
open MeasureTheory Matrix
open scoped NNReal ComplexOrder InnerProductSpace
noncomputable section
attribute [local instance] vpGroup vpSpace
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem binary_ordered_weights (D E : Density (Fin 2)) (hd : D.matrix.PosDef)
    (he : E.matrix.PosDef) (hr : ratioGroup D hd = ratioGroup E he) :
    weights D = weights E := by
  obtain ⟨e,h⟩ := binary_weights D E hd he hr
  apply (D.positive.isHermitian.eigenvalues_eq_eigenvalues_iff E.positive.isHermitian).mpr
  rw [D.positive.isHermitian.charpoly_eq,E.positive.isHermitian.charpoly_eq]
  exact Fintype.prod_equiv e _ _ (fun i => by
    rw [show D.positive.isHermitian.eigenvalues i = E.positive.isHermitian.eigenvalues (e i) from h i])

theorem binary_law_eq (D E : Density (Fin 2)) (hd : D.matrix.PosDef)
    (he : E.matrix.PosDef) (ν η : Measure (Fin 2)) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hw : ∀ i, ν.real {i} = weights D i) (hz : ∀ i, η.real {i} = weights E i)
    (hr : ratioGroup D hd = ratioGroup E he) : ν = η := by
  apply Measure.ext_of_singleton
  intro i
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top η _)).mp
  change ν.real {i} = η.real {i}
  rw [hw,hz,binary_ordered_weights D E hd he hr]

theorem product_implementation_unique {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
    [Group G] [DecidableEq G]
    {U V : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS)}
    (hu : implementsProductShift ν G U) (hv : implementsProductShift ν G V) : U = V := by
  let p := matrixProductState ν G
  apply MonoidHom.ext
  intro g
  apply DFunLike.coe_injective
  apply DenseRange.equalizer (cyclic_dense p) (U g).continuous (V g).continuous
  funext a
  have eq := (hu.2.1 g a).trans (hv.2.1 g a).symm
  have e := DFunLike.congr_fun eq (cyclicVector p)
  have aux (T : p.GNS ≃ₗᵢ[ℂ] p.GNS) (ht : T (cyclicVector p) = cyclicVector p) :
      T.symm (cyclicVector p) = cyclicVector p := T.symm_apply_eq.mpr ht.symm
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,aux _ (hu.1 g),aux _ (hv.1 g)] at e
  exact e
end
end Entropy
