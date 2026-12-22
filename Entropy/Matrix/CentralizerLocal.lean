import Entropy.Matrix.FaithfulVector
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


theorem centralizer_local_entropies (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i}) :
    let T := infiniteMatrixAlgebra G I
    let p := matrixProductState ν G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let q := fun i => ν.real {i}
    ∃ (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (P : Channel T T),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      (∀ A (i k : Config A I), P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if blockWeight q i = blockWeight q k then
          tensorWord (localUnits S.site S.commute (baseHom S b)) i k else 0) ∧
      ∃ (φ : Channel T (vnData V)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
        (s : FaithfulNormalState V),
        (∀ x, (φ x : V.toStarSubalgebra).val = p.gnsStarAlgHom (P x)) ∧
        Generating (concretePredual V) S α φ ∧
        (∀ a : V.toStarSubalgebra, s.ρ a = ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ) ∧
        ∃ (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
          (v : ChannelFamily (vnData V) (fun A : Finset G => Config A I)),
          (∀ A, v.ch A = projectedRestriction S r φ A) ∧
          (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧
          (∀ A i k, v.ch A (single i k 1) =
            φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) ∧
          ∀ A, let D := jointDensity (modularPair s.model) (v.ch A) (v.ch A)
            vonEntropy (marginalA D) = size A * spectralSum q ∧
            vonEntropy D = eigenEntropy q A ∧
            mutualInfo D = 2 * size A * spectralSum q - eigenEntropy q A ∧
            sInf (matrixTestValues (modularPair s.model) (v.ch A)) =
              -size A * spectralSum q + eigenEntropy q A := by
  intro T p V q
  obtain ⟨S,b,P,hb,hP,φ,α,m,hφ,hg,hξ,ha,hi,ht,r,v,hv,tv,hw,hd⟩ :=
    centralizer_shift_data ν G hν
  have hs := (shift_word_charts ν G hν S b hb).1
  have hn : ⟪cyclicVector p,cyclicVector p⟫_ℂ = 1 := by rw [← hξ]; exact m.norm
  let s := faithfulCentralizer (shiftClosure ν G) (cyclicVector p) hn hs
  have he : ∀ a b, (modularPair s.model).form a b = (modularPair m).form a b :=
    fun a b => (centralizer_state_pair _ _ hn hs a b).trans (ht a b).symm
  refine ⟨S,b,P,hb,hP,φ,α,s,hφ,hg,fun _ => rfl,r,v,hv,tv,hw,?_⟩
  intro A
  dsimp only
  rw [same_form_joint _ _ he, same_form_tests _ _ he]
  obtain ⟨h₁,h₂,h₃⟩ := hd A
  refine ⟨h₁,h₂,?_,h₃⟩
  rw [mutualInfo,marginal_entropy_exchange _ (modular_symmetry m),h₁,h₂]
  ring

end
end Entropy
