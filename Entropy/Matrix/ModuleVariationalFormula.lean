import Entropy.Matrix.ModuleVariationalProduct
import Entropy.Matrix.ModuleVariationalGNS
import Entropy.Matrix.ModuleVariational
namespace Entropy
open VonNeumannAlgebra MeasureTheory Matrix Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] vpGroup vpSpace
variable {I ι : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [DecidableEq ι] [Fintype ι] [Nonempty ι]
local notation "G" => FreeGroup ι

/-- Appendix A, Theorem A.3. Both suprema over joint cyclic couplings
satisfying (A.4) are maxima. The product diagonal realizes dimension one. -/
theorem module_variational_formula (hν : ∀ i, 0 < ν.real {i})
    (V : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS))
    (him : implementsProductShift ν G V) :
    let ξ := cyclicVector (matrixProductState ν G)
    let N := stateCentralizer (shiftClosure ν G) ξ
    let H := spectralSum (fun i => ν.real {i})
    let X := {p : ModuleStatistics ι | moduleAdmissible N ξ V p}
    let dimRate := fun p : ModuleStatistics ι =>
      f p.1 + ((((Fintype.card ι : ℝ)-1)*Real.log p.2.2 : ℝ) : EReal)
    (∀ p ∈ X, dimRate p ≤ (H : EReal)) ∧
      (∃ p ∈ X, p.2.2 = 1 ∧ f p.1 = (H : EReal)) ∧
      IsGreatest ((fun p : ModuleStatistics ι => f p.1 - f p.2.1) '' X) (H : EReal) ∧
      IsGreatest (dimRate '' X) (H : EReal) := by
  intro ξ N H X dimRate
  letI : Infinite G := free_rank_infinite ι
  let T := infiniteMatrixAlgebra G I
  let p := matrixProductState ν G
  let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg p h
    rw [show p 1 = 1 from productFunctional_one ν G,map_zero] at e
    exact one_ne_zero e⟩⟩
  have hr : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hsp := shift_eigen_span ν G hν
  obtain ⟨A,_⟩ := concrete_shift_model ν hν rfl V him
  obtain ⟨S,⟨b,hb⟩,hs⟩ := infinite_matrix_shift G I
  have hw (g) (a : T) (z : p.GNS) : π (S.shift g a) (V g z) = V g (π a z) := by
    have e : (V g).conjStarAlgEquiv (π a) = π (S.shift g a) :=
      (him.2.1 g a).trans (congrArg π (Subtype.ext (hs g a)).symm)
    rw [← e,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  have upper (q : ModuleStatistics ι) (hq : moduleAdmissible N ξ V q) :
      f q.2.1 = (((1 - (Fintype.card ι : ℝ))*Real.log q.2.2 : ℝ) : EReal) ∧
      f q.1 - f q.2.1 ≤ (H : EReal) := by
    have h := module_class_upper hr S b π ξ (marginalA (siteJoint ν)) hsp
      (module_product_power ν S b hb) V him.1 hw A.factor q hq
    rw [siteJoint_marginal] at h
    exact h
  obtain ⟨S',b',P,hb',hP,φ,α,_,hα,hφ,hg,_⟩ := implemented_shift_data ν G hν V him
  have hh (B) (i : Config B I) :
      (φ (tensorWord (localUnits S'.site S'.commute (baseHom S' b')) i i) : N.toStarSubalgebra).val =
        π (tensorWord (localUnits S'.site S'.commute (baseHom S' b')) i i) :=
    (hφ _).trans (congrArg π ((hP B i i).trans (if_pos rfl)))
  obtain ⟨⟨Q,_,hgen,hval⟩,_⟩ := centralizer_abelian_lower ν ι hν S' b' hb' φ α hg hh
  have hsep (x) (hx : x ∈ N) := A.separates x ((stateCentralizer_iff _ _ x).mp hx).1
  have htr (x) (hx : x ∈ N) (y) (hy : y ∈ N) : vecForm ξ (x*y) = vecForm ξ (y*x) :=
    ((stateCentralizer_iff _ _ x).mp hx).2 y ((stateCentralizer_iff _ _ y).mp hy).1
  obtain ⟨q,hq,ht,he⟩ := module_diagonal_admissible hr N ξ hsp.1 hsep htr V him.1
    (module_product_ergodic ν hν V him) α hα Q hgen
  have hv : f q.1 = (H : EReal) := he.trans hval
  have hmax := module_variational_maximum (ι := ι) (moduleAdmissible N ξ V)
    (fun z => z.1) (fun z => z.2.1) (fun z => z.2.2) H upper q hq ht hv
  exact ⟨fun z hz => hmax.2.2 ⟨z,hz,rfl⟩,⟨q,hq,ht,hv⟩,hmax⟩
end
end Entropy
