import Entropy.Matrix.MatrixMarginal
namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

def presentedAction (G : Type) [Group G] [DecidableEq G]
    (α : G →* (vnData (stateCentralizer (shiftClosure ν G) (cyclicVector (matrixProductState ν G))) ≃⋆ₐ[ℂ]
      vnData (stateCentralizer (shiftClosure ν G) (cyclicVector (matrixProductState ν G))))) : Prop :=
    let T := infiniteMatrixAlgebra G I
    let p := matrixProductState ν G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let q := fun i => ν.real {i}
    let τ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    ∃ (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (φ : Channel T (vnData V))
      (m : ModularModel (vnData (shiftClosure ν G)) p.GNS)
      (r : VectorPairing (vnData V) p.GNS)
      (z : ChannelFamily (vnData V) (fun A : Finset G => Config A I)),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧ Generating (concretePredual V) S α φ ∧
      m.ξ = cyclicVector p ∧
      CentralMarginal (A := T) p.gnsStarAlgHom m φ τ V.toStarSubalgebra.subtype ∧
      (∀ a b, r.form a b = τ (a*b)) ∧
      (∀ g a b, r.form (α g a) (α g b) = r.form a b) ∧ LocalEntropyLaw r q z ∧
      (∀ A i k, z.ch A (single i k 1) =
        φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k))

theorem exists_presented_action (G : Type) [Group G] [DecidableEq G]
    (hν : ∀ i, 0 < ν.real {i}) : ∃ α, presentedAction ν G α := by
  obtain ⟨S,b,u,α,h⟩ := matrix_marginal ν G hν
  exact ⟨α,S,b,u,h⟩

end
end Entropy
