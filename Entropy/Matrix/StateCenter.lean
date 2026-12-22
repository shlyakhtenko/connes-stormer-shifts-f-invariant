import Entropy.Matrix.StateChannels
import Entropy.Matrix.CenterAction

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
  {ι : Type} [DecidableEq ι] [Fintype ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))

def stateCenterModel := restrictModular (A := vnData (vnCenter M)) (centerEmbedding M) s.model

def stateCenterRestriction : CenterRestriction (modularPair s.model) (concretePredual M) α
    (modularPair (stateCenterModel s)) (concretePredual (vnCenter M)) (centerAction M α) where
  incl := centerEmbedding M
  injective := center_embedding_injective M
  image := center_embedding_range M
  equivariant _ _ := rfl
  pairing := restrict_modular_form _ _
  normal := center_normal M

def stateLeftRight := normalizedActionValue (modularPair s.model) (concretePredual M) α
    (modularPair (stateCenterModel s)) (concretePredual (vnCenter M)) (centerAction M α)
    (stateCenterRestriction s α)

theorem state_normalization (z : EReal) : stateLeftRight s α = some z ↔
    ∃ a b, actionValue (modularPair s.model) (concretePredual M) α = some a ∧
      actionValue (modularPair (stateCenterModel s)) (concretePredual (vnCenter M))
        (centerAction M α) = some b ∧ summablePair a b ∧
      (↑((2 : ℝ)⁻¹) : EReal) * (a + b) = z := by
  unfold stateLeftRight normalizedActionValue
  generalize actionValue (modularPair s.model) (concretePredual M) α = x
  generalize actionValue (modularPair (stateCenterModel s)) (concretePredual (vnCenter M))
    (centerAction M α) = y
  cases x <;> cases y <;> simp [normalizeCenter]

end
end Entropy
