import Entropy.Matrix.ShiftData
import Entropy.Matrix.LabelFamily
import Entropy.Matrix.LabelEntropy

namespace Entropy
open MeasureTheory Matrix
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [Fintype K] [DecidableEq K] (r : I → K)

theorem matrix_label_entropies (ι : Type) [DecidableEq ι] (hν : ∀ i, 0 < ν.real {i}) :
    let N := shiftClosure ν (FreeGroup ι)
    let p := matrixProductState ν (FreeGroup ι)
    ∃ (S : TensorSystem (FreeGroup ι) (infiniteMatrixAlgebra (FreeGroup ι) I))
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (α : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N)) (m : ModularModel (vnData N) p.GNS)
      (v : ChannelFamily (vnData N) (fun A : Finset (FreeGroup ι) => Config A I)),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (FreeGroup ι → I)) waveSite).val =
        waveSite g x) ∧
      Generating (concretePredual N) S α (shiftInclusion ν (FreeGroup ι)) ∧
      m.ξ = cyclicVector p ∧
      (∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x) ∧
      (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧
      (∀ A i k, v.ch A (single i k 1) =
        shiftInclusion ν (FreeGroup ι) (tensorWord (labelUnits r S b) i k)) ∧
      (∀ A, matrixSiteEntropy (modularPair m) (v.ch A) =
        size A * spectralSum (fun i => ν.real {i})) ∧
      ∀ A B, A ⊆ B →
        vonEntropy (jointDensity (modularPair m) (v.ch A) (v.ch B)) =
          size A * spectralSum (fun k => ∑ i, if r i = k then ν.real {i} else 0) +
          size (B \ A) * spectralSum (fun i => ν.real {i}) := by
  intro N p
  obtain ⟨S,b,α,m,hb,hg,hξ,ha,hi,_,u,_,_,hu,hp⟩ := matrix_shift_data ν (FreeGroup ι) hν
  obtain ⟨v,hv,ht⟩ := label_channel_family r S b (shiftInclusion ν (FreeGroup ι)) α hg.2.1 u hu
  refine ⟨S,b,α,m,v,hb,hg,hξ,ha,ht,?_,?_,?_⟩
  · intro A i k
    rw [hv,pinch_single,label_word_apply]
    split <;> simp [hu]
  · intro A
    exact (pinched_product_entropies ν r (modularPair m) (u.ch A) (v.ch A)
      (hv A) (hp A) (labelPinching r) (fun _ => rfl)).2
  · exact fun _ _ h => label_nested_entropy ν r (modularPair m) α u v hi
      (modular_symmetry m) hv ht hp h

end
end Entropy
