import Entropy.Matrix.ModuleVariationalClass
import Entropy.Matrix.ConcreteShiftModel
import Entropy.Matrix.ShiftEigenSpan
import Entropy.Matrix.ShiftDensity
import Entropy.Matrix.CentralizerValue
import Entropy.Matrix.AbelianLower
namespace Entropy
open VonNeumannAlgebra MeasureTheory Matrix Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 180000
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem module_product_marginal (i k : I) :
    (marginalA (siteJoint ν)).matrix i k =
      if i = k then (ν.real {i} : ℂ) else 0 := by
  rw [marginalA_entry,Finset.sum_eq_single i]
  · rw [siteJoint_entry]
    by_cases h : i = k
    · subst k
      simp [rootMass,← sq,← Complex.ofReal_pow,Real.sq_sqrt measureReal_nonneg]
    simp [h,Ne.symm h]
  · intro j _ hj
    rw [siteJoint_entry,if_neg (fun h => hj h.1.symm)]
  simp

theorem module_product_power {G : Type} [Group G] [DecidableEq G]
    (S : TensorSystem G (infiniteMatrixAlgebra G I))
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
      waveSite g x)
    (A : Finset G) (i k : Config A I) :
    let p := matrixProductState ν G
    vecForm (cyclicVector p) (p.gnsStarAlgHom
      (tensorWord (localUnits S.site S.commute (baseHom S b)) k i)) =
      powerEntry (marginalA (siteJoint ν)) i k := by
  intro p
  have h (a : infiniteMatrixAlgebra G I) :
      vecForm (cyclicVector p) (p.gnsStarAlgHom a) = productFunctional ν G a := by
    have e := cyclic_pair p 1 a
    rw [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] at e
    exact e
  rw [h,site_word_state ν S b hb,power_entry_prod]
  simp_rw [module_product_marginal]
  by_cases e : i = k
  · subst k; simp [configMass]
  rw [if_neg (Ne.symm e)]
  obtain ⟨g,hg⟩ := Function.ne_iff.mp e
  exact (Finset.prod_eq_zero (Finset.mem_univ g) (if_neg hg)).symm

theorem module_product_ergodic {G : Type} [Group G] [DecidableEq G] [Infinite G]
    (hν : ∀ i, 0 < ν.real {i})
    (U : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS))
    (him : implementsProductShift ν G U) :
    let p := matrixProductState ν G
    let N := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    ∀ x ∈ N, (∀ g, (U g).conjStarAlgEquiv x = x) →
      ∃ c : ℂ, x = c • (1 : p.GNS →L[ℂ] p.GNS) := by
  intro p N x hx h
  obtain ⟨A,_⟩ := concrete_shift_model ν hν rfl U him
  apply A.factor x hx
  apply mem_commutant_iff.mpr
  intro y hy
  have hl := A.asymptotic zero_lt_one zero_lt_one
    ((module_eigen_one _ _ _).mpr hy) ((module_eigen_one _ _ _).mpr hx)
  simp only [h] at hl
  have hz : ‖(y*x-x*y) (cyclicVector p)‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hl
  have hm := ((stateCentralizer_iff _ _ _).mp (N.sub_mem (N.mul_mem hy hx) (N.mul_mem hx hy))).1
  exact sub_eq_zero.mp (A.separates _ hm (norm_eq_zero.mp hz))
end
end Entropy
