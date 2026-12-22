import Entropy.Matrix.LineInformation
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000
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
local notation "u" => stateChart s α hg
local notation "p" => modularPair s.model
open Filter Topology

include hp in
theorem stationary_line_bound
    {J : D → Type} [∀ B, Fintype (J B)] [∀ B, DecidableEq (J B)]
    [∀ B, Nonempty (J B)] [Subsingleton (J ∅)]
    (v : ChannelFamily (vnData M) J)
    (hv : ∀ g, Translates v (Equiv.mulLeft g) (α g)) :
    lineScore p v ≤ lineInformation p v ∧
    Tendsto (blockInformation p v) atTop (𝓝 (lineInformation p v)) ∧
    lineInformation p v ≤ lineInformation p (u).family := by
  obtain ⟨_,hi,hc,_⟩ := state_channel_limits s α hp hg hg
  have hs := modular_symmetry s.model
  refine line_information_bound p hs (u).family v (fun g =>
    twoSite_invariant p (u).family v (Equiv.mulLeft g) (α g)
      (state_pair_transport s s (α g) (hp g)) ((u).translate g) (hv g)) ?_ hc hi
  intro B
  let L := twoSiteEntropy p (u).family v
  refine one_sided_limit p (concretePredual M) α S (u).retract φ hs
    (modular_normal s.model _ s.model_normal) hg (v.ch B)
    (fun A => pairEval L A B) (fun A => pairEval L A ∅) ?_ ?_
  · intro A
    rw [← (u).restrict]
    exact (twoSite_eval p (u).family v A B).trans (joint_entropy_exchange p hs _ _)
  intro A
  rw [← (u).restrict]
  exact twoSite_first p (u).family v A

def stationaryLineRates : Set ℝ :=
  {r | ∃ (J : D → Type) (_ : ∀ B, Fintype (J B)) (_ : ∀ B, DecidableEq (J B))
      (_ : ∀ B, Nonempty (J B)) (_ : Subsingleton (J ∅)) (v : ChannelFamily (vnData M) J),
    (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧
    Tendsto (blockInformation p v) atTop (𝓝 r)}

include hp in
theorem stationary_line_maximum :
    IsGreatest (stationaryLineRates s α) (lineInformation p (u).family) := by
  refine ⟨⟨(u).index,(u).finite,(u).dec,(u).inhabited,(u).empty,(u).family,(u).translate,
    (stationary_line_bound s α hp hg (u).family (u).translate).2.1⟩,?_⟩
  rintro r ⟨J,hf,hd,hn,he,v,hv,ht⟩
  obtain ⟨_,ht',hle⟩ := stationary_line_bound s α hp hg v hv
  exact (tendsto_nhds_unique ht ht').le.trans hle
end
end Entropy
