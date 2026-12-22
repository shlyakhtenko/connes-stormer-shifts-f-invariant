import Entropy.Matrix.PinchedData

namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

  {K : Type} [Fintype K] [DecidableEq K] (l : I → K)

def HasLabelValue {ι : Type} [DecidableEq ι] [Fintype ι]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : VonNeumannAlgebra H) (m : ModularModel (vnData V) H)
    (α : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V)) : Prop :=
  actionValue (modularPair m) (concretePredual V) α =
    some ((2 * spectralSum (fun i => ν.real {i}) -
      spectralSum (fun k => ∑ i, if l i = k then ν.real {i} else 0) : ℝ) : EReal)

def PinchedValueStatement (ι : Type) [DecidableEq ι] [Fintype ι] : Prop :=
    let T := infiniteMatrixAlgebra (FreeGroup ι) I
    let p := matrixProductState ν (FreeGroup ι)
    ∃ (S : TensorSystem (FreeGroup ι) T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (P : Channel T T),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra ((FreeGroup ι) → I)) waveSite).val =
        waveSite g x) ∧
      (∀ A (i k : Config A I), P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        tensorWord (labelUnits l S b) i k) ∧
      let V := pinchedClosure (T := T) p.gnsStarAlgHom P
      ∃ (φ : Channel T (vnData V)) (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V))
        (m : ModularModel (vnData V) p.GNS),
        (∀ x, (φ x : V.toStarSubalgebra).val = p.gnsStarAlgHom (P x)) ∧
        Generating (concretePredual V) S α φ ∧ m.ξ = cyclicVector p ∧
        (∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x) ∧
        (∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b) ∧
        HasLabelValue ν l V m α

theorem pinched_shift_value (ι : Type) [DecidableEq ι] [Fintype ι] (hν : ∀ i, 0 < ν.real {i}) :
    PinchedValueStatement ν l ι := by
  unfold PinchedValueStatement
  dsimp only
  obtain ⟨S,b,P,hb,hP,h⟩ := pinched_shift_data ν l (FreeGroup ι) hν
  refine ⟨S,b,P,hb,hP,?_⟩
  let V := pinchedClosure (T := infiniteMatrixAlgebra (FreeGroup ι) I) (matrixProductState ν (FreeGroup ι)).gnsStarAlgHom P
  obtain ⟨φ,α,m,hφ,hg,hξ,ha,hi,_,r,v,hr,ht,_,hp⟩ := h
  refine ⟨φ,α,m,hφ,hg,hξ,ha,hi,?_⟩
  exact vn_label_value ν V m α l S φ hg ha hi r v hr ht hp

end
end Entropy
