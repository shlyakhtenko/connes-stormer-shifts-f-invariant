import Entropy.Matrix.CentralizerFactor
import Entropy.Matrix.CentralizerShift

namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]


theorem matrix_centralizer_irreducible (G : Type) [Group G] [DecidableEq G] [Infinite G]
    (hν : ∀ i, 0 < ν.real {i}) :
    let N := shiftClosure ν G
    let ξ := cyclicVector (matrixProductState ν G)
    ∀ a ∈ N, (∀ b ∈ stateCentralizer N ξ, Commute a b) → ∃ c : ℂ, a = c • (1 : _ →L[ℂ] _) := by
  intro N ξ a hmem hc
  let T := infiniteMatrixAlgebra G I
  let p := matrixProductState ν G
  let q := fun i => ν.real {i}
  obtain ⟨S,⟨b,hb⟩,_⟩ := infinite_matrix_shift G I
  have h1 : p 1 = 1 := productFunctional_one ν G
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg p h
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  choose w hw' using full_block_equiv S b
  let j := fun A => (S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))
  let s := localUnits S.site S.commute (baseHom S b)
  have hj (A) (i k : Config A I) : j A (single i k 1) = tensorWord s i k := hw' A i k
  have hr (A) : (j A).range = (S.incl A).range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨w A x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (w A).surjective x
      exact ⟨y,rfl⟩
  have hd' : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set T))
    simp_rw [hr]
    exact S.dense
  let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
  have hw (a : T) : ⟪ξ,π a ξ⟫_ℂ = p a := by
    simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] using cyclic_pair p 1 a
  obtain ⟨P,hP,_,_⟩ := spectral_expectation q (fun i => (hν i).ne') S b
  let ω := productFunctional ν G
  have hω (a : T) : ⟪ξ,π a ξ⟫_ℂ = ω a := hw a
  have hs' := site_word_state ν S b hb
  obtain ⟨m,hm,ha,_,_⟩ := matrix_shift_modular ν hν S b hb
  refine exchange_factor s j hj q π ξ hd' (cyclic_dense p) (fun i => (q i : ℂ))
    (fun A i k => (hw _).trans (hs' A i k)) m hm ha ?_ a hmem hc
  intro A i k he
  have h := centralizer_of_trace ξ π ω hω _ (spectral_global_trace S b ω q hs' P hP
    (tensorWord (localUnits S.site S.commute (baseHom S b)) i k))
  rw [hP,if_pos he] at h
  exact h

theorem matrix_centralizer_factor (G : Type) [Group G] [DecidableEq G] [Infinite G]
    (hν : ∀ i, 0 < ν.real {i}) :
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector (matrixProductState ν G))
    ∀ a : vnData V, (∀ b : vnData V, Commute a b) → ∃ c : ℂ, a = c • (1 : vnData V) := by
  intro V a hc
  let x : V.toStarSubalgebra := a
  obtain ⟨c,h⟩ := matrix_centralizer_irreducible ν G hν x.val
    ((stateCentralizer_iff _ _ _).mp x.property).1
    (fun y hy => congrArg (fun z : V.toStarSubalgebra => z.val)
      (hc (⟨y,hy⟩ : V.toStarSubalgebra)).eq)
  exact ⟨c,Subtype.ext h⟩

end
end Entropy
