import Entropy.Matrix.JointProfiles
import Entropy.Channel.Normalization
namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
local notation "Γ" => FreeGroup Unit
local notation "D" => Finset Γ
variable (α : Γ →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (hp : ∀ g a, s.ρ (α g a) = s.ρ a)
  {T : AlgebraData} {S : TensorSystem Γ T} {φ : Channel T (vnData M)}
  (hg : Generating (concretePredual M) S α φ)
local notation "p" => modularPair s.model
local notation "u" => stateChart s α hg
open Filter Topology Matrix
variable {J : D → Type} [∀ B, Fintype (J B)] [∀ B, DecidableEq (J B)] [∀ B, Nonempty (J B)]
  (q : ∀ A, J A → J A → vnData M → ℂ)

include hg in
theorem joint_fixed_block (h : StationaryJoint s α q) (B : D) :
    ∃ σ : ∀ A, Density (J B × (u).index A),
      (∀ A i j, (σ A).matrix i j = q B j.1 i.1 ((u).family.ch A (single i.2 j.2 1))) ∧
      Tendsto (fun A => vonEntropy (σ A) - lineEntropy p (u).family A)
        atTop (𝓝 ((jointProfile q).2 B)) := by
  obtain ⟨v,hv⟩ := recover_joint_channel s (q B) (h.gram B) (h.marginal B)
  refine ⟨fun A => jointDensity p v ((u).family.ch A),?_,?_⟩
  · intro A i j
    rw [← hv]
    exact modular_symmetry s.model _ _
  change Tendsto _ _ (𝓝 (sInf (jointTestValues (A := vnData M) (q B))))
  rw [← hv,joint_test_values]
  refine one_sided_limit p (concretePredual M) α S (u).retract φ (modular_symmetry s.model)
    (modular_normal s.model _ s.model_normal) hg v
    (fun A => vonEntropy (jointDensity p v ((u).family.ch A)))
    (lineEntropy p (u).family) ?_ ?_
  · intro A
    rw [← (u).restrict]
  intro A
  rw [lineEntropy,(u).restrict]
end
end Entropy
