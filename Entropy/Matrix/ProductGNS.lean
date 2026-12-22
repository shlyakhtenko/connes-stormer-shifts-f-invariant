import Entropy.Matrix.ProductState
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

namespace Entropy
open MeasureTheory UniformSpace
open scoped ComplexOrder InnerProductSpace
noncomputable section

variable {M : AlgebraData} (f : M →ₚ[ℂ] ℂ)

def cyclicVector : f.GNS := ↑(f.toPreGNS 1)

theorem cyclic_apply (a : M) :
    f.gnsStarAlgHom a (cyclicVector f) = (f.toPreGNS a : f.GNS) := by
  change f.gnsNonUnitalStarAlgHom a (f.toPreGNS 1 : f.GNS) = _
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
  change (f.toPreGNS (a * 1) : f.GNS) = _
  rw [mul_one]

theorem cyclic_pair (a b : M) :
    ⟪f.gnsStarAlgHom a (cyclicVector f),f.gnsStarAlgHom b (cyclicVector f)⟫_ℂ =
      f (star a * b) := by
  rw [cyclic_apply,cyclic_apply,Completion.inner_coe]
  rfl

theorem cyclic_dense : DenseRange (fun a => f.gnsStarAlgHom a (cyclicVector f)) := by
  simp_rw [cyclic_apply]
  exact Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange
    (Completion.continuous_coe _)

variable {I : Type} [DecidableEq I] [Fintype I] [Nonempty I] [MeasurableSpace I]
  [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  (G : Type) [DecidableEq G]

def matrixProductState : infiniteMatrixAlgebra G I →ₚ[ℂ] ℂ where
  toLinearMap := (productFunctional ν G).toLinearMap
  monotone' := by
    intro a b hab
    change productFunctional ν G a ≤ productFunctional ν G b
    rw [← sub_nonneg,← map_sub]
    obtain ⟨c,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
    exact (congrArg (fun x : infiniteMatrixAlgebra G I => 0 ≤ productFunctional ν G x)
      hc).mpr (productFunctional_positive ν c)

theorem matrix_product_cyclic :
    let p := matrixProductState ν G
    ∃ ξ : p.GNS, ⟪ξ,ξ⟫_ℂ = 1 ∧ DenseRange (fun a => p.gnsStarAlgHom a ξ) ∧
      ∀ a, ⟪ξ,p.gnsStarAlgHom a ξ⟫_ℂ = p a := by
  intro p
  refine ⟨cyclicVector p,?_,cyclic_dense p,?_⟩
  · have h := cyclic_pair p 1 1
    simp only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] at h
    exact h.trans (productFunctional_one ν G)
  · intro a
    simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] using cyclic_pair p 1 a

end
end Entropy
