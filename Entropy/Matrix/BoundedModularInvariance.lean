import Entropy.Matrix.ArcPhaseRange
import Entropy.Matrix.ArcPhaseExpansion
import Mathlib.Analysis.Normed.Group.Tannery

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S

theorem phase_recovery_near_zero : ∀ᶠ r : ℝ in 𝓝 0, phaseRecovery S r := by
  filter_upwards [phaseRegularized_series S, phaseMoment_near_zero] with r hsum hn
  intro X v w
  let L := (innerSL ℂ w).comp ((modularPhase S (-r)).comp
    (X.comp (ContinuousLinearMap.apply ℂ H v)))
  have h := (L.hasSum hsum).const_smul (phaseMoment r 0)
  have hh : HasSum (fun n => ⟪w,phaseMoment r n • modularPhase S (-r) (arcVector S X v n)⟫_ℂ)
      (phaseMoment r 0 * ⟪w,(modularPhase S (-r) * X * modularPhase S r) ((F^4) v)⟫_ℂ) := by
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, modularPhase_apply]
    refine h.congr_fun ?_
    intro n
    rw [map_smul, smul_smul, mul_div_cancel₀ _ hn, inner_smul_right]
    rfl
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun s n => arcPair S X v w n (phaseCalc S (phaseMean r n s)))
    (g := fun n => ⟪w,phaseMoment r n • modularPhase S (-r) (arcVector S X v n)⟫_ℂ)
    (((arcVector_sum S X v).mul_left (2 * Real.pi)).mul_left ‖w‖)
    (fun n => (innerSL ℂ w).continuous.continuousAt.tendsto.comp
      (phaseStrong S r n (arcVector S X v n)))
    (arcGood.mono fun _ hs n => arcPairBound S X v w n _ (phaseMean_op_bound S r n hs.1 hs.2))
  rw [hh.tsum_eq] at ht
  exact ht.congr' (arcGood.mono fun s hs => (phaseExpansion S X v w r hs.1 hs.2).tsum_eq)

open VonNeumannAlgebra
variable (M : VonNeumannAlgebra H) (ξ : H)
  (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)
local notation "T" => orbitStandard M ξ hc hs

theorem bounded_modular_invariance (r : ℝ) {x : H →L[ℂ] H} (hx : x ∈ M) :
    modularPhase T (-r) * x * modularPhase T r ∈ M :=
  phase_normalizes_of_local_recovery M ξ hc hs r (phase_recovery_near_zero T) hx

theorem bounded_modular_invariance_iff (r : ℝ) (x : H →L[ℂ] H) :
    modularPhase T (-r) * x * modularPhase T r ∈ M ↔ x ∈ M := by
  refine ⟨fun h => ?_, bounded_modular_invariance M ξ hc hs r⟩
  have hi := bounded_modular_invariance M ξ hc hs (-r) h
  rw [neg_neg, ← mul_assoc, ← mul_assoc, (modularPhase_inverse T r).2, one_mul,
    mul_assoc, (modularPhase_inverse T r).2, mul_one] at hi
  exact hi
end
end Entropy
