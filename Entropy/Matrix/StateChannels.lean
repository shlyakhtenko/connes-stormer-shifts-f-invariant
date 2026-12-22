import Entropy.Matrix.StateTransport

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
variable {ι : Type} [DecidableEq ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (hp : ∀ g a, s.ρ (α g a) = s.ρ a)
  {T T' : AlgebraData} {S : TensorSystem (FreeGroup ι) T}
  {S' : TensorSystem (FreeGroup ι) T'} {φ : Channel T (vnData M)} {ψ : Channel T' (vnData M)}
  (hg : Generating (concretePredual M) S α φ)
  (hk : Generating (concretePredual M) S' α ψ)

def stateChart (hg : Generating (concretePredual M) S α φ) : GeneratorChart S φ α :=
  (modular_generator_chart s.model hg).some

local notation "u₁" => stateChart s α hg
local notation "u₂" => stateChart s α hk

include hp in
theorem state_channel_limits :
    let p := modularPair s.model
    let L := twoSiteEntropy p (u₁).family (u₂).family
    Submodular L ∧ (∀ g U, L (U.map (simultaneous g).toEmbedding) = L U) ∧
    Conditional (fun B A => pairEval L A B)
      (fun A => sInf (matrixTestValues p ((u₁).family.ch A))) ∧
    Conditional (pairEval L) (fun B => sInf (matrixTestValues p ((u₂).family.ch B))) := by
  refine chart_pairing_limits s.model u₁ u₂ ?_
    (fun g => state_pair_transport s s (α g) (hp g)) hg hk
  exact s.model_normal

variable [Fintype ι]
local notation "D" => Finset (FreeGroup ι)

include hp in
theorem state_channel_independence :
    let p := modularPair s.model
    let a : D → ℝ := fun A => matrixSiteEntropy p ((u₁).family.ch A)
    let b : D → ℝ := fun B => matrixSiteEntropy p ((u₂).family.ch B)
    let c : D → ℝ := fun A => sInf (matrixTestValues p ((u₁).family.ch A))
    let d : D → ℝ := fun B => sInf (matrixTestValues p ((u₂).family.ch B))
    (f a ≠ (⊥ : EReal) ∨ f c ≠ ⊥) → (f b ≠ (⊥ : EReal) ∨ f d ≠ ⊥) →
    ∀ b₁ b₂ : FBasis ι, basisInf (basisShift b₁) 1 a - basisInf (basisShift b₁) 1 c =
      basisInf (basisShift b₂) 1 b - basisInf (basisShift b₂) 1 d := by
  simp only [(u₁).restrict, (u₂).restrict]
  exact compatible_independence (modularPair s.model) (concretePredual M) α S S'
    (u₁).retract (u₂).retract φ ψ (u₁).family (u₂).family (u₁).restrict (u₂).restrict
    (u₁).translate (u₂).translate (fun g => state_pair_transport s s (α g) (hp g))
    (modular_symmetry s.model) (modular_normal s.model _ s.model_normal) hg hk

end
end Entropy
