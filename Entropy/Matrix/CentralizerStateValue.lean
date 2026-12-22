import Entropy.Matrix.ScalarState
import Entropy.Matrix.CentralizerValue

namespace Entropy
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] vpGroup vpSpace labelShift
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  {ι : Type} [DecidableEq ι] [Fintype ι]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) (m : ModularModel (vnData N) H)
  (α : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))


open scoped Classical

theorem centralizer_state_normalized (ι : Type) [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (hν : ∀ i, 0 < ν.real {i}) :
    let G := FreeGroup ι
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
        (∀ g a, s.ρ (α g a) = s.ρ a) ∧
        stateLeftRight s α =
          some (if Fintype.card ι = 1 ∨ ∀ i j, q i = q j then (spectralSum q : EReal) else ⊤) := by
  intro G T p V q
  obtain ⟨S,b,P,hb,hP,φ,β,m,hφ,hg,hξ,ha,hi,ht,r,v,hv,tv,_,hd⟩ := centralizer_shift_data ν G hν
  have hs := (shift_word_charts ν G hν S b hb).1
  have hn : ⟪cyclicVector p,cyclicVector p⟫_ℂ = 1 := by rw [← hξ]; exact m.norm
  let s := faithfulCentralizer (shiftClosure ν G) (cyclicVector p) hn hs
  have he : ∀ a b, (modularPair s.model).form a b = (modularPair m).form a b :=
    fun a b => (centralizer_state_pair _ _ hn hs a b).trans (ht a b).symm
  refine ⟨S,b,P,hb,hP,φ,β,s,hφ,hg,fun _ => rfl,?_,?_⟩
  · intro g a
    have h := hi g a 1
    rw [map_one] at h
    erw [ht,ht] at h
    exact h
  haveI : Infinite G := free_rank_infinite ι
  obtain ⟨c,hc⟩ := vn_spectral_values ν V m β S φ hg ha hi (matrix_centralizer_factor ν G hν)
    r v hv tv Fintype.card_pos hν hd
  have hx : actionValue (modularPair s.model) (concretePredual V) β =
      actionValue (modularPair m) (concretePredual V) β :=
    conjugate_action_value (StarAlgEquiv.refl : vnData V ≃⋆ₐ[ℂ] vnData V) (fun _ _ => rfl)
      (fun x => ⟨x, fun _ => rfl⟩) (fun x => ⟨x, fun _ => rfl⟩) (fun a b => (he a b).symm)
  rw [factor_state_value s β (matrix_centralizer_factor ν G hν),hx,← point_value ι]
  exact hc

end
end Entropy
