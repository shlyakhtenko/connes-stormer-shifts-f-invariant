import Entropy.Matrix.SpectralPartition
import Entropy.Matrix.DiagonalMASA
import Entropy.Matrix.ShiftIrreducible

namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]



theorem centralizer_abelian_lower (ι : Type) [DecidableEq ι] [Fintype ι] (hν : ∀ i, 0 < ν.real {i}) :
    let T := infiniteMatrixAlgebra (FreeGroup ι) I
    let p := matrixProductState ν (FreeGroup ι)
    let ξ := cyclicVector p
    let V := stateCentralizer (shiftClosure ν (FreeGroup ι)) ξ
    let q := fun i => ν.real {i}
    let τ := fun a : V.toStarSubalgebra => ⟪ξ,a.val ξ⟫_ℂ
    ∀ (S : TensorSystem (FreeGroup ι) T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra ((FreeGroup ι) → I)) waveSite).val =
        waveSite g x) →
      ∀ (φ : Channel T (vnData V)) (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V)),
      Generating (concretePredual V) S α φ →
      (∀ A (i : Config A I),
        (φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i i) : V.toStarSubalgebra).val =
          p.gnsStarAlgHom (tensorWord (localUnits S.site S.commute (baseHom S b)) i i)) →
      (∃ Q : OrbitPartition (κ := ι) α I,
        (∀ A i, (orbitWord α Q A i : V.toStarSubalgebra).val =
          p.gnsStarAlgHom (tensorWord (localUnits S.site S.commute (baseHom S b)) i i)) ∧
        generatesMASA α τ Q ∧ orbitRate α τ Q = (spectralSum q : EReal)) ∧
      (spectralSum q : EReal) ≤ abelianInvariant α τ := by
  intro T p ξ V q τ S b hb φ α hg hf
  have h1 : p 1 = 1 := productFunctional_one ν (FreeGroup ι)
  letI : Nontrivial (infiniteMatrixAlgebra (FreeGroup ι) I).carrier := ⟨⟨1,0,fun h => by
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
  obtain ⟨m,hm,ha,_,_⟩ := matrix_shift_modular ν hν S b hb
  let ρ : (vnData V).carrier →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := V.toStarSubalgebra.subtype
  obtain ⟨Q,hQ⟩ := spectral_partition (ι := ι) π ρ α S b φ Subtype.val_injective hg.2.1 hf
  have hv (A) (i : Config A I) : ρ (orbitWord α Q A i) = π (j A (single i i 1)) := by
    rw [hj]; exact hQ A i
  have hgen : generatesMASA α τ Q := product_diagonal_generates π ξ j ρ α Q hv hd'
    (cyclic_dense p) m hm ha Subtype.val_injective (fun x => (x : V.toStarSubalgebra).property)
  have hr : orbitRate α τ Q = (spectralSum q : EReal) := by
    apply product_diagonal_rate π ξ j ρ α Q hv q (by simp [q])
    intro A i
    rw [hw,hj]
    exact (site_word_state ν S b hb A i i).trans (if_pos rfl)
  exact ⟨⟨Q,hQ,hgen,hr⟩,le_sSup ⟨I,inferInstance,inferInstance,Q,hgen,hr⟩⟩

theorem product_diagonal_lower (ι : Type) [DecidableEq ι] [Fintype ι] (hν : ∀ i, 0 < ν.real {i}) :
    let T := infiniteMatrixAlgebra (FreeGroup ι) I
    let p := matrixProductState ν (FreeGroup ι)
    let ξ := cyclicVector p
    let V := stateCentralizer (shiftClosure ν (FreeGroup ι)) ξ
    let q := fun i => ν.real {i}
    let τ := fun a : V.toStarSubalgebra => ⟪ξ,a.val ξ⟫_ℂ
    ∃ (S : TensorSystem (FreeGroup ι) T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (φ : Channel T (vnData V)) (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V)),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra ((FreeGroup ι) → I)) waveSite).val =
        waveSite g x) ∧ Generating (concretePredual V) S α φ ∧
      (∃ Q : OrbitPartition (κ := ι) α I,
        (∀ A i, (orbitWord α Q A i : V.toStarSubalgebra).val =
          p.gnsStarAlgHom (tensorWord (localUnits S.site S.commute (baseHom S b)) i i)) ∧
        generatesMASA α τ Q ∧ orbitRate α τ Q = (spectralSum q : EReal)) ∧
      (spectralSum q : EReal) ≤ abelianInvariant α τ := by
  intro T p ξ V q τ
  obtain ⟨S,b,P,hb,hP,φ,α,m,hφ,hg,_⟩ := centralizer_shift_data ν (FreeGroup ι) hν
  refine ⟨S,b,φ,α,hb,hg,centralizer_abelian_lower ν ι hν S b hb φ α hg ?_⟩
  intro A i
  rw [hφ,hP,if_pos rfl]

end
end Entropy
