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
set_option quotPrecheck false
local notation "a" => lineEntropy p (u).family
local notation "b" => lineTests p (u).family
local notation "L" => lineInformation p (u).family
open Filter Topology

include hp hg in
theorem line_normalization :
    channelValue a b = some (L : EReal) ∧
    normalizeCenter (channelValue a b) (some 0) = some (↑(L / 2) : EReal) := by
  have ht := fun g => state_pair_transport s s (α g) (hp g)
  obtain ⟨ha,hi,hz,_⟩ := line_marginal p α ht (u).family (u).translate
  obtain ⟨hl,he,hc,_⟩ := state_channel_limits s α hp hg hg
  obtain ⟨bz,bs,bi⟩ := conditional_law (pair_law hl he).swap hc
  have ea := (line_limit ha hi hz (line_entropy_lower p (u).family)).1
  have eb : f b = ((f b).toReal : EReal) :=
    (line_limit bs bi bz (line_tests_lower p (u).family ha hi)).1
  have e : channelValue a b = some (L : EReal) := by
    unfold channelValue lineInformation
    rw [ea,eb,EReal.toReal_coe,EReal.toReal_coe,← EReal.coe_sub]
    simp
  refine ⟨e,?_⟩
  rw [e,← EReal.coe_zero,normalize_finite,add_zero]

include hp hg in
theorem quantum_line :
    channelValue a b = some (L : EReal) ∧
    IsLUB (profileScores (couplingProfiles s α)) L ∧
    IsGreatest (profileRates (couplingProfiles s α)) L ∧
    (∃ q : ∀ A, (u).index A → (u).index A → vnData M → ℂ,
      Nonempty (StationaryJoint s α q) ∧
      (∀ A i j x, q A i j x = (p).form x
        (φ (S.incl A (((u).retract A).project (Matrix.single i j 1))))) ∧
      Tendsto (fun n : ℕ => ((jointProfile q).1 (lineBlock n) -
        (jointProfile q).2 (lineBlock n)) / n) atTop (𝓝 L)) ∧
    normalizeCenter (channelValue a b) (some 0) = some (↑(L / 2) : EReal) := by
  obtain ⟨hn,hf⟩ := line_normalization s α hp hg
  obtain ⟨hs,hr⟩ := line_suprema s α hp hg
  rw [coupling_score_set s α hp,coupling_rate_set s α hp]
  refine ⟨hn,hs,hr,?_,hf⟩
  refine ⟨fun A => jointEntries s ((u).family.ch A),
    (stationary_joint_iff s α hp _).mpr ⟨(u).family,(u).translate,fun _ => rfl⟩,?_,?_⟩
  · intro A i j x
    change (p).form x ((u).family.ch A (Matrix.single i j 1)) = _
    rw [(u).restrict]
    rfl
  rw [channel_profile]
  exact (stationary_line_bound s α hp hg _ (u).translate).2.1
end
end Entropy
