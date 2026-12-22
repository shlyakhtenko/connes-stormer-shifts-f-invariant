import Entropy.Matrix.MatrixMarginal
import Entropy.Matrix.ShiftIrreducible
import Entropy.Matrix.ModularEigen
import Entropy.Matrix.MirrorAction
namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem shift_word_charts (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i})
    (S : TensorSystem G (infiniteMatrixAlgebra G I))
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) :
    let T := infiniteMatrixAlgebra G I
    let p := matrixProductState ν G
    let ξ := cyclicVector p
    let N := shiftClosure ν G
    (∀ a ∈ N, a ξ = 0 → a = 0) ∧ oppositeCyclic N ξ ∧
    ∃ j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T,
      (∀ A, (j A).range = (S.incl A).range) ∧
      (∀ A i k, j A (single i k 1) = tensorWord (localUnits S.site S.commute (baseHom S b)) i k) ∧
      ∀ A i k, stateEigen N ξ ((blockWeight (rootMass ν) i / blockWeight (rootMass ν) k)^2)
        (p.gnsStarAlgHom (j A (single i k 1))) := by
  intro T p ξ N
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
  have hq (i : I) : rootMass ν i ≠ 0 := (Real.sqrt_pos.mpr (hν i)).ne'
  have hw (a : T) : ⟪ξ,π a ξ⟫_ℂ = p a := by
    simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] using cyclic_pair p 1 a
  have hn : ⟪ξ,ξ⟫_ℂ = 1 := by
    simpa only [map_one,ContinuousLinearMap.one_apply,h1] using hw 1
  have hp (A) (i k : Config A I) : ⟪ξ,π (j A (single i k 1)) ξ⟫_ℂ =
      if i = k then (blockWeight (rootMass ν) i : ℂ)^2 else 0 := by
    rw [hw,hj,rootMass_sq]
    exact site_word_state ν S b hb A i k
  obtain ⟨m,hm,ha,he⟩ := product_modular_model π _ hq s j hj ξ hd' (cyclic_dense p) hn hp
  refine ⟨cyclic_separates π ξ m hm ha (cyclic_dense p),?_,j,hr,hj,?_⟩
  · rw [← hm]
    apply opposite_cyclic m ha
    intro y
    apply closure_mono _ (show y ∈ closure (Set.range (fun a => π a m.ξ)) by
      rw [hm]; exact cyclic_dense p y)
    rintro _ ⟨a,rfl⟩
    exact ⟨normalInclusion π a,rfl⟩
  intro A i k
  rw [← hm]
  exact word_eigen π (rootMass ν) j m ha (fun A X => by rw [hm]; exact he A X) A i k

theorem shift_charts (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i})
    (S : TensorSystem G (infiniteMatrixAlgebra G I))
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) :
    let T := infiniteMatrixAlgebra G I
    let p := matrixProductState ν G
    let ξ := cyclicVector p
    let N := shiftClosure ν G
    (∀ a ∈ N, a ξ = 0 → a = 0) ∧ oppositeCyclic N ξ ∧
    ∃ j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T,
      (∀ A, (j A).range = (S.incl A).range) ∧
      ∀ A i k, stateEigen N ξ ((blockWeight (rootMass ν) i / blockWeight (rootMass ν) k)^2)
        (p.gnsStarAlgHom (j A (single i k 1))) := by
  obtain ⟨hs,ho,j,hr,_,he⟩ := shift_word_charts ν G hν S b hb
  exact ⟨hs,ho,j,hr,he⟩

end
end Entropy
