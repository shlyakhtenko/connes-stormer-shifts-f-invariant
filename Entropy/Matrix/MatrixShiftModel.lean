import Entropy.Matrix.ShiftModel
import Entropy.Matrix.RatioIndex

namespace Entropy
open MeasureTheory Matrix
open scoped NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [Group G] [DecidableEq G] [Infinite G]

theorem matrix_shift_model (hν : ∀ i, 0 < ν.real {i})
    {B : Subgroup ℝ≥0ˣ} (hB : massRatioGroup ν hν = B)
    (S : TensorSystem G (infiniteMatrixAlgebra G I))
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
      waveSite g x)
    (U : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS))
    (hf : ∀ i, U i (cyclicVector (matrixProductState ν G)) = cyclicVector (matrixProductState ν G))
    (hu : ∀ i a, (U i).conjStarAlgEquiv ((matrixProductState ν G).gnsStarAlgHom a) =
      (matrixProductState ν G).gnsStarAlgHom (S.shift i a))
    (hn : ∀ i a, a ∈ shiftClosure ν G ↔ (U i).conjStarAlgEquiv a ∈ shiftClosure ν G) :
    let p := matrixProductState ν G
    ∃ A : ShiftModel (ratioInclusion B) (shiftClosure ν G) (cyclicVector p) U I,
      ∀ g X, A.F g X = p.gnsStarAlgHom (S.site g (b X)) := by
  intro p
  let T := infiniteMatrixAlgebra G I
  let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
  let ξ := cyclicVector p
  let s := localUnits S.site S.commute (baseHom S b)
  let F := fun g => π.comp ((S.site g).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) b))
  obtain ⟨hsep,_,j,hr,hj,he⟩ := shift_word_charts ν G hν S b hb
  have hd : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set T))
    simp_rw [hr]
    exact S.dense
  have hg : DenseRange (fun a => π a ξ) := cyclic_dense p
  have hξ : ξ ≠ 0 := by
    have h := cyclic_pair p 1 1
    rw [map_one,ContinuousLinearMap.one_apply,star_one,one_mul,
      show p 1 = 1 from productFunctional_one ν G] at h
    intro hz
    change ⟪ξ,ξ⟫_ℂ = 1 at h
    rw [hz,inner_zero_left] at h
    exact zero_ne_one h
  have hw (A) (i k : Config A I) : ∃ g, stateEigen (normalClosure π) ξ (ratioInclusion B g)
      (π (j A (single i k 1))) := by
    obtain ⟨g,h⟩ := ratio_block ν hν hB i k
    exact ⟨g,by rw [h]; exact he A i k⟩
  obtain ⟨r,hr'⟩ := relative_masses ν hν hB
  refine ⟨⟨hξ,hsep,?_,block_total π ξ j _ hd hw hg,block_generates π ξ j _ hd hw,
    hf,hn,?_,F,r,block_site_generates π ξ j s hj hd hg,?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro a ha h
    exact matrix_centralizer_irreducible ν G hν a ((stateCentralizer_iff _ _ _).mp ha).1
      (fun y hy => (VonNeumannAlgebra.mem_commutant_iff.mp h y hy).symm)
  · intro t r x y ht hr hx hy
    exact shift_asymptotic π ξ (rootMass ν) j s hj S.shift
      (fun i g _ _ => (S.shifted i g _).symm) U hf hu hn hd hg he ht hr hx hy
  · intro i g hi X Y
    exact (S.commute i g hi (b X) (b Y)).map π
  · intro g i k
    let A : Finset G := {g}
    let a : I → Config A I := fun t _ => t
    have e (i : I) : blockWeight (rootMass ν) (a i) ^ 2 = ν.real {i} := by
      simp [blockWeight,a,A,rootMass,Real.sq_sqrt measureReal_nonneg]
    have h := he A (a i) (a k)
    rw [div_pow,e,e,hj] at h
    simp only [A,tensorWord,Finset.noncommProd_singleton,wordEntry,
      dif_pos (Finset.mem_singleton_self g)] at h
    rw [hr']
    exact h
  · intro i g a k
    change (U i).conjStarAlgEquiv (π (S.site g (b (single a k 1)))) =
      π (S.site (i*g) (b (single a k 1)))
    rw [← S.shifted]
    exact hu i _

end
end Entropy
