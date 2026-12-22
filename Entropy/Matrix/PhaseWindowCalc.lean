import Entropy.Matrix.PhaseScalarError
import Entropy.Matrix.PhaseRate

namespace Entropy
open Filter Set
open scoped InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S

omit [Nontrivial H] in
theorem phase_calc_real (f : ℝ → ℝ) :
    phaseCalc S (fun d => (f d : ℂ)) = cfc f D := by
  simp [phaseCalc]

theorem phase_calc_sq :
    phaseCalc S (fun d => (↑(arcF d^2) : ℂ)) = F^2 := by
  rw [phase_calc_real S (fun d => arcF d^2),
    cfc_pow arcF 2 D arcF_cont.continuousOn (offset_selfadjoint S), arcAbsolute]

theorem phase_calc_damped (t : ℝ) :
    modularPhase S t * F^2 = phaseCalc S (fun d => arcPhase t d * ↑(arcF d^2)) := by
  apply phase_cancel S
  rw [mul_assoc, show F^2 * F^4 = F^4 * F^2 by rw [← pow_add,← pow_add],
    ← mul_assoc, modularPhase_mul_four]
  let g := fun d => (↑(arcF d^2) : ℂ)
  let k := fun d => (↑(arcF d^4) : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp (arcF_cont.pow 2)
  have hk : Continuous k := Complex.continuous_ofReal.comp (arcF_cont.pow 4)
  change phaseCalc S (fun d => arcPhase t d * k d) * F^2 = _
  rw [← phase_calc_sq, ← phaseCalc_four, phaseCalc_mul S (phaseDamped_cont t) hg,
    phaseCalc_mul S (phase_square_cont t) hk]
  congr 1
  funext d
  unfold g k
  ring

theorem window_cont_spec (n : ℕ) : ContinuousOn (offsetWindow n) (spectrum ℝ D) :=
  (log_window_continuous n).comp (f := offsetScale) (by unfold offsetScale; fun_prop)
    (fun _ h => offset_scale_mem (arcSpec S h))

theorem standard_log_offset (n : ℕ) : standardLogApprox S n = cfc (offsetWindow n) D :=
  (cfc_comp (logWindow (logCut n) (1-logCut n)) offsetScale D (offset_selfadjoint S)
    ((log_window_continuous n).mono (image_subset_iff.mpr (fun _ h => offset_scale_mem (arcSpec S h))))
    (by unfold offsetScale; fun_prop)).symm
theorem phase_operator_error {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    ‖(modularPhase S t - 1 - ((t:ℂ)*Complex.I) • standardLogApprox S n) * F^2‖ ≤
      2 * (48*t^2 + t*(4/(n:ℝ))) := by
  let z := (t:ℂ)*Complex.I
  let a := fun d => arcPhase t d * (↑(arcF d^2) : ℂ)
  let b := fun d => (↑(arcF d^2) : ℂ)
  let c := fun d => (↑(offsetWindow n d) : ℂ)
  have ha : ContinuousOn a (spectrum ℝ D) := (phase_square_cont t).continuousOn
  have hb : ContinuousOn b (spectrum ℝ D) :=
    (Complex.continuous_ofReal.comp (arcF_cont.pow 2)).continuousOn
  have hc : ContinuousOn c (spectrum ℝ D) :=
    Complex.continuous_ofReal.comp_continuousOn (window_cont_spec S n)
  have hz : ContinuousOn (fun _ => z) (spectrum ℝ D) := continuousOn_const
  have he : z • standardLogApprox S n = phaseCalc S (fun d => z * c d) := by
    rw [← phaseCalc_mul_on S hz hc, phaseCalc_const, smul_mul_assoc, one_mul, standard_log_offset]
    exact congrArg (z • ·) (phase_calc_real S (offsetWindow n)).symm
  rw [sub_mul, sub_mul, one_mul, phase_calc_damped, he, ← phase_calc_sq,
    phaseCalc_sub_on S ha hb, phaseCalc_mul_on S (f := fun d => z * c d) (hz.mul hc) hb,
    phaseCalc_sub_on S (f := fun d => a d - b d) (g := fun d => z * c d * b d)
      (ha.sub hb) ((hz.mul hc).mul hb)]
  refine phaseCalc_bound S _ (by positivity) (fun d hd => ?_)
  have h := phase_error_bound ht (arcSpec S hd) hn
  unfold phaseErrorFn at h
  rw [sub_mul, sub_mul, one_mul] at h
  exact h

end
end Entropy
