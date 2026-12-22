import Entropy.Matrix.MassRatio
import Entropy.Matrix.MatrixConjugacy

namespace Entropy
open MeasureTheory Matrix
open scoped NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Group G] [DecidableEq G]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem base_ratio_eigen (hν : ∀ i, 0 < ν.real {i})
    (S : TensorSystem G (infiniteMatrixAlgebra G I))
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) (i k : I) :
    let p := matrixProductState ν G
    ∃ x, stateEigen (shiftClosure ν G) (cyclicVector p)
      ((massUnit ν hν i / massUnit ν hν k).val : ℝ) x ∧ x ≠ 0 := by
  intro p
  obtain ⟨_,_,j,_,he⟩ := shift_charts ν G hν S b hb
  let A : Finset G := {1}
  let d : I → Config A I := fun a _ => a
  have hw (a : I) : blockWeight (rootMass ν) (d a) ^ 2 = ν.real {a} := by
    simp [blockWeight,d,A,rootMass,Real.sq_sqrt measureReal_nonneg]
  have h := he A (d i) (d k)
  rw [div_pow,hw,hw] at h
  rw [Units.val_div_eq_div_val,NNReal.coe_div]
  refine ⟨_,h,?_⟩
  let f := p.gnsStarAlgHom.comp (j A)
  intro hz
  change siteUnit f (d i) (d k) = 0 at hz
  have hzero (a : Config A I) : siteUnit f a a = 0 := by
    calc
      _ = siteUnit f a (d i)*siteUnit f (d i) (d k)*siteUnit f (d k) a := by
        simp [site_unit_mul]
      _ = 0 := by rw [hz,mul_zero,zero_mul]
  have h₁ := site_unit_sum f
  simp only [hzero,Finset.sum_const_zero] at h₁
  have hu := cyclic_pair p 1 1
  rw [map_one,h₁.symm,ContinuousLinearMap.zero_apply,inner_zero_left,star_one,one_mul,
    show p 1 = 1 from productFunctional_one ν G] at hu
  exact zero_ne_one hu

theorem shift_ratio_mem (hν : ∀ i, 0 < ν.real {i})
    (S : TensorSystem G (infiniteMatrixAlgebra G I))
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) (u : ℝ≥0ˣ) :
    let p := matrixProductState ν G
    ∀ x, stateEigen (shiftClosure ν G) (cyclicVector p) (u.val : ℝ) x → x ≠ 0 →
      u ∈ massRatioGroup ν hν := by
  intro p x hx hn
  obtain ⟨hs,_,j,hj,he⟩ := shift_charts ν G hν S b hb
  have hd : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set (infiniteMatrixAlgebra G I)))
    simp_rw [hj]
    exact S.dense
  obtain ⟨A,i,k,h⟩ := detect_ratio (T := infiniteMatrixAlgebra G I)
    p.gnsStarAlgHom (cyclicVector p) (rootMass ν) j hd (cyclic_dense p) he hx
    (fun hz => hn (hs x hx.1 hz))
  exact mass_ratio_mem ν hν i k u h

end
end Entropy
