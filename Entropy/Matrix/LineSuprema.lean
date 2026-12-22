import Entropy.Matrix.LineChartData
import Entropy.Matrix.OffsetScore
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
variable (z : GeneratorChart S φ α)
local notation "p" => modularPair s.model
open Filter Topology

include hp hg in
theorem chart_line_bound
    {J : D → Type} [∀ B, Fintype (J B)] [∀ B, DecidableEq (J B)]
    [∀ B, Nonempty (J B)] [Subsingleton (J ∅)]
    (v : ChannelFamily (vnData M) J)
    (hv : ∀ g, Translates v (Equiv.mulLeft g) (α g)) :
    lineScore p v ≤ lineInformation p v ∧
    Tendsto (blockInformation p v) atTop (𝓝 (lineInformation p v)) ∧
    lineInformation p v ≤ lineInformation p z.family := by
  have hl :
      let L := twoSiteEntropy p z.family z.family
      Submodular L ∧ (∀ g U, L (U.map (simultaneous g).toEmbedding) = L U) ∧
      Conditional (fun B A => pairEval L A B)
        (fun A => sInf (matrixTestValues p (z.family.ch A))) ∧
      Conditional (pairEval L) (fun B => sInf (matrixTestValues p (z.family.ch B))) := by
    refine chart_pairing_limits s.model z z ?_
      (fun g => state_pair_transport s s (α g) (hp g)) hg hg
    exact s.model_normal
  obtain ⟨_,hi,hc,_⟩ := hl
  have hs := modular_symmetry s.model
  refine line_information_bound p hs z.family v (fun g =>
    twoSite_invariant p z.family v (Equiv.mulLeft g) (α g)
      (state_pair_transport s s (α g) (hp g)) (z.translate g) (hv g)) ?_ hc hi
  intro B
  let L := twoSiteEntropy p z.family v
  refine one_sided_limit p (concretePredual M) α S z.retract φ hs
    (modular_normal s.model _ s.model_normal) hg (v.ch B)
    (fun A => pairEval L A B) (fun A => pairEval L A ∅) ?_ ?_
  · intro A
    rw [← z.restrict]
    exact (twoSite_eval p z.family v A B).trans (joint_entropy_exchange p hs _ _)
  intro A
  rw [← z.restrict]
  exact twoSite_first p z.family v A


include hp in
theorem line_suprema :
    IsLUB (lineScores p α) (lineInformation p (stateChart s α hg).family) ∧
      IsGreatest (stationaryLineRates s α) (lineInformation p (stateChart s α hg).family) := by
  letI : Nontrivial (vnData M) := ⟨0,1,by
    intro h
    have e := congrArg s.ρ h
    rw [map_zero,s.unit] at e
    exact zero_ne_one e⟩
  obtain ⟨I,fi,di,ni,w,q,hq⟩ := line_chart_data S φ
  have ht := fun g => state_pair_transport s s (α g) (hp g)
  obtain ⟨z',hz⟩ := offset_scores p α ht S φ w q hq hg.2.1
  have e : lineInformation p (stateChart s α hg).family = lineInformation p z'.family :=
    le_antisymm (chart_line_bound s α hp hg z' _ (stateChart s α hg).translate).2.2 (stationary_line_bound s α hp hg _ z'.translate).2.2
  refine ⟨?_,stationary_line_maximum s α hp hg⟩
  rw [e]
  obtain ⟨ha,hi,he,_⟩ := line_marginal p α ht z'.family z'.translate
  refine line_blocking_supremum ha hi he (line_entropy_lower p z'.family)
    (d := lineTests p z'.family) (chart_line_bound s α hp hg z' _ z'.translate).2.1 ?_ hz
  rintro _ ⟨J,hf,hd,hn,hem,v,hv,rfl⟩
  exact (chart_line_bound s α hp hg z' v hv).1.trans (chart_line_bound s α hp hg z' v hv).2.2
end
end Entropy
