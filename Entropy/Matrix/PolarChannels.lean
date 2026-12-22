import Entropy.Matrix.PolarAction
import Entropy.Matrix.ChartLimits

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)
  (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)
  (hn : ⟪ξ,ξ⟫_ℂ = 1)
local notation "P" => polarModel M ξ hc hs hn

variable {ι : Type} [DecidableEq ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (hp : ∀ g (a : M.toStarSubalgebra), vecForm ξ (α g a).val = vecForm ξ a.val)
  {T T' : AlgebraData} {S : TensorSystem (FreeGroup ι) T}
  {S' : TensorSystem (FreeGroup ι) T'} {φ : Channel T (vnData M)} {ψ : Channel T' (vnData M)}
  (hg : Generating (concretePredual M) S α φ)
  (hk : Generating (concretePredual M) S' α ψ)

def polarChart (hg : Generating (concretePredual M) S α φ) : GeneratorChart S φ α :=
  (modular_generator_chart P hg).some

local notation "u₁" => polarChart M ξ hc hs hn α hg
local notation "u₂" => polarChart M ξ hc hs hn α hk

include hp in
theorem polar_channel_limits :
    let p := modularPair P
    let L := twoSiteEntropy p (u₁).family (u₂).family
    Submodular L ∧ (∀ g U, L (U.map (simultaneous g).toEmbedding) = L U) ∧
    Conditional (fun B A => pairEval L A B)
      (fun A => sInf (matrixTestValues p ((u₁).family.ch A))) ∧
    Conditional (pairEval L) (fun B => sInf (matrixTestValues p ((u₂).family.ch B))) := by
  refine chart_pairing_limits P u₁ u₂ ?_
    (fun g => polar_pair_invariant M ξ hc hs hn (α g) (hp g)) hg hk
  intro x y
  obtain ⟨w,hw⟩ := concrete_normal M x y
  refine ⟨w,fun b => ?_⟩
  erw [(polar_model_spec M ξ hc hs hn).2.1]
  exact hw b

variable [Fintype ι]
local notation "D" => Finset (FreeGroup ι)

include hp in
theorem polar_channel_independence :
    let p := modularPair P
    let a : D → ℝ := fun A => matrixSiteEntropy p ((u₁).family.ch A)
    let b : D → ℝ := fun B => matrixSiteEntropy p ((u₂).family.ch B)
    let c : D → ℝ := fun A => sInf (matrixTestValues p ((u₁).family.ch A))
    let d : D → ℝ := fun B => sInf (matrixTestValues p ((u₂).family.ch B))
    (f a ≠ (⊥ : EReal) ∨ f c ≠ ⊥) → (f b ≠ (⊥ : EReal) ∨ f d ≠ ⊥) →
    ∀ b₁ b₂ : FBasis ι, basisInf (basisShift b₁) 1 a - basisInf (basisShift b₁) 1 c =
      basisInf (basisShift b₂) 1 b - basisInf (basisShift b₂) 1 d := by
  simp only [(u₁).restrict, (u₂).restrict]
  exact compatible_independence (modularPair P) (concretePredual M) α S S'
    (u₁).retract (u₂).retract φ ψ (u₁).family (u₂).family (u₁).restrict (u₂).restrict
    (u₁).translate (u₂).translate (fun g => polar_pair_invariant M ξ hc hs hn (α g) (hp g))
    (modular_symmetry P) (polar_pair_normal M ξ hc hs hn) hg hk

end
end Entropy
