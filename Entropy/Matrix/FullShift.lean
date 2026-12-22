import Entropy.Matrix.ProductGenerating
import Entropy.Matrix.NormalAction

namespace Entropy
open MeasureTheory Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] vpGroup vpSpace
variable {G I : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem site_word_state (S : TensorSystem G (infiniteMatrixAlgebra G I))
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
      waveSite g x)
    (A : Finset G) (i k : Config A I) :
    productFunctional ν G (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass (fun t => (ν.real {t} : ℂ)) i else 0 := by
  let f : infiniteMatrixAlgebra G I →⋆ₐ[ℂ] waveAlgebra (G → I) := (siteClosure (T := waveAlgebra (G → I)) waveSite).subtype
  have he : f (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      tensorWord waveWords i k := by
    unfold tensorWord
    erw [Finset.map_noncommProd]
    apply noncommProd_congr rfl
    intro g hg
    rw [wordEntry,wordEntry,dif_pos hg,dif_pos hg]
    exact (hb g (single (i ⟨g,hg⟩) (k ⟨g,hg⟩) 1)).trans (wave_single _ _ _)
  exact (congrArg (productFunctional ν G)
    (show (tensorWord (localUnits S.site S.commute (baseHom S b)) i k :
      siteClosure (T := waveAlgebra (G → I)) waveSite) =
        ⟨tensorWord waveWords i k,wave_word_local A i k⟩ from Subtype.ext he)).trans
          (productFunctional_word ν A i k)

def shiftClosure (G : Type) [DecidableEq G] :=
  normalClosure (M := infiniteMatrixAlgebra G I) (matrixProductState ν G).gnsStarAlgHom

def shiftInclusion (G : Type) [DecidableEq G] :
    Channel (infiniteMatrixAlgebra G I) (vnData (shiftClosure ν G)) :=
  homChannel (normalInclusion (M := infiniteMatrixAlgebra G I) (matrixProductState ν G).gnsStarAlgHom)

theorem full_shift_generating (G : Type) [Group G] [DecidableEq G] :
    ∃ (S : TensorSystem G (infiniteMatrixAlgebra G I))
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (α : G →* (vnData (shiftClosure ν G) ≃⋆ₐ[ℂ] vnData (shiftClosure ν G))),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      Generating (concretePredual (shiftClosure ν G)) S α (shiftInclusion ν G) := by
  obtain ⟨S,⟨b,hb⟩,hs⟩ := infinite_matrix_shift G I
  obtain ⟨U,_,hu,hN⟩ := matrix_product_normal_shift ν G
  obtain ⟨ξ,_,hd,hw⟩ := matrix_product_cyclic ν G
  let N := shiftClosure ν G
  let p := matrixProductState ν G
  let α := vnAction N U hN
  have h1 : p 1 = 1 := productFunctional_one ν G
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg p h
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  refine ⟨S,b,α,hb,?_⟩
  refine matrix_product_generating (M := vnData N) (concretePredual N) S α (shiftInclusion ν G)
    p.gnsStarAlgHom N.toStarSubalgebra.subtype ξ ?_ Subtype.val_injective
    (vn_normal N) hd (fun a => a.property) (fun _ => rfl) (productFunctional ν G) hw
    (productFunctional_one ν G) b (fun t => (ν.real {t} : ℂ)) (site_word_state ν S b hb)
  intro g x
  apply Subtype.ext
  exact (congrArg p.gnsStarAlgHom (Subtype.ext (hs g x))).trans (hu g x).symm

end
end Entropy
