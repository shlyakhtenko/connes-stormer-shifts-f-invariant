import Entropy.Matrix.DensityBowen
import Entropy.Matrix.RestrictConjugacy

namespace Entropy
open MeasureTheory Matrix Unitary
open scoped InnerProductSpace ComplexOrder
noncomputable section
attribute [local instance] vpGroup vpSpace labelShift
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 140000
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  (ι : Type) [DecidableEq ι] [Fintype ι] (D : Density I)


variable (ν : Measure I) [IsProbabilityMeasure ν]
local notation "M(" ν ")" => shiftClosure ν (FreeGroup ι)
local notation "Ω(" ν ")" => cyclicVector (matrixProductState ν (FreeGroup ι))
local notation "V(" ν ")" => stateCentralizer (M(ν)) (Ω(ν))
local notation "Full(" ν ")" => FreeGroup ι →* (vnData (M(ν)) ≃⋆ₐ[ℂ] vnData (M(ν)))
local notation "Central(" ν ")" => FreeGroup ι →* (vnData (V(ν)) ≃⋆ₐ[ℂ] vnData (V(ν)))
local notation "ψ(" ν ")" => (fun a : (M(ν)).toStarSubalgebra => ⟪Ω(ν),(Subtype.val a) (Ω(ν))⟫_ℂ)
local notation "τ(" ν ")" => (fun a : (V(ν)).toStarSubalgebra => ⟪Ω(ν),(Subtype.val a) (Ω(ν))⟫_ℂ)

def RecoversDensity (α : Full(ν)) (β : Central(ν)) : Prop :=
    Nonempty (CentralizerAction α ψ(ν) β τ(ν)) ∧
    abelianInvariant β τ(ν) = (vonEntropy D : EReal) ∧
    let N := shiftClosure ν (FreeGroup ι)
    let p := matrixProductState ν (FreeGroup ι)
    let ξ := cyclicVector p
    let μ := labelMeasure pointLaw ι
    let δ := inducedAction (label_preserving (ι := ι) pointLaw)
    ∃ (S : TensorSystem (FreeGroup ι) (infiniteMatrixAlgebra (FreeGroup ι) I))
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (m : ModularModel (vnData N) p.GNS),
      (∀ A : Finset (FreeGroup ι), ∀ X : FreeGroup ι → Matrix I I ℂ,
        productFunctional ν (FreeGroup ι) (A.noncommProd (fun g => S.site g (b (conjStarAlgAut ℂ (Matrix I I ℂ) (eigenRotation D) (X g))))
          (fun i _ j _ hij => S.commute i j hij _ _)) =
        ∏ g ∈ A, (D.matrix * X g).trace) ∧
      Generating (concretePredual N) S α (shiftInclusion ν (FreeGroup ι)) ∧
      m.ξ = ξ ∧ (∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x) ∧
      (∃ c : CenterRestriction (modularPair m) (concretePredual N) α
          (probabilityPair μ) (functionPredual μ) δ,
        normalizedActionValue (modularPair m) (concretePredual N) α
          (probabilityPair μ) (functionPredual μ) δ c = some (vonEntropy D : EReal))

theorem density_actions (hd : D.matrix.PosDef) :
    ∃ (μ : Measure I) (_ : IsProbabilityMeasure μ) (α : Full(μ)) (β : Central(μ)),
      RecoversDensity ι D μ α β := by
  obtain ⟨μ,hμ,S,b,α,β,m,hp,hg,hξ,ha,hc,hn,ht,_⟩ := density_bowen_recovery ι D hd
  exact ⟨μ,hμ,α,β,hc,ht,S,b,m,hp,hg,hξ,ha,hn⟩

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J] (E : Density J)

theorem density_conjugacy_entropy (hd : D.matrix.PosDef) (he : E.matrix.PosDef) :
    ∃ (μ : Measure I) (_ : IsProbabilityMeasure μ) (α : Full(μ)) (β : Central(μ))
      (η : Measure J) (_ : IsProbabilityMeasure η) (γ : Full(η)) (δ : Central(η)),
      RecoversDensity ι D μ α β ∧ RecoversDensity ι E η γ δ ∧
      (ShiftConjugate β τ(μ) δ τ(η) ∨ ShiftConjugate α ψ(μ) γ ψ(η) → vonEntropy D = vonEntropy E) := by
  obtain ⟨μ,hμ,α,β,hD⟩ := density_actions ι D hd
  obtain ⟨η,hη,γ,δ,hE⟩ := density_actions ι E he
  exact ⟨μ,hμ,α,β,η,hη,γ,δ,hD,hE,entropy_recovery hD.1.some hE.1.some hD.2.1 hE.2.1⟩
end
end Entropy
