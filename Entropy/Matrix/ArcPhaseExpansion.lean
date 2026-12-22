import Entropy.Matrix.ArcPhaseIntegral

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S



variable (X : H →L[ℂ] H) (v w : H)

theorem phaseExpansion (r : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    HasSum (fun n => arcPair S X v w n (phaseCalc S (phaseMean r n s))) (phaseTest r S X v w s) := by
  obtain ⟨B,hB⟩ := arcTruncBound S hs'
  let b := fun n => ‖w‖ * (B * ‖arcVector S X v n‖)
  have hb : Summable b := ((arcVector_sum S X v).mul_left B).mul_left _
  have hi (n : ℕ) := (phaseIntegral S r n hs hs').1
  have ht := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Icc (-s) s))
    («F» := fun n t => arcPair S X v w n (arcPhase r t • cfc (arcKernel n t) D))
    (f := fun t => arcPhase r t * ((arcF t)⁻¹ • ⟪w,diskSeries S (F * X * F) v (t:ℂ)⟫_ℂ))
    (fun n _ => b n)
    (fun n => ((arcPair S X v w n).integrable_comp (hi n)).aestronglyMeasurable)
    (fun n => ae_restrict_of_forall_mem measurableSet_Icc fun t h =>
      arcPairBound S X v w n _ (by rw [norm_smul, arcPhase_norm, one_mul]; exact hB t h n))
    (Eventually.of_forall fun _ => hb)
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (ae_restrict_of_forall_mem measurableSet_Icc fun t h =>
      by simpa only [map_smul, smul_eq_mul] using
        (arcPair_sum S X v w ((abs_le.mpr h).trans_lt hs')).mul_left (arcPhase r t))
  rw [phaseTest,intervalIntegral.integral_of_le (by linarith : -s ≤ s),← integral_Icc_eq_integral_Ioc]
  refine ht.congr_fun ?_
  intro n
  rw [(phaseIntegral S r n hs hs').2, (arcPair S X v w n).integral_comp_comm (hi n)]

end
end Entropy
