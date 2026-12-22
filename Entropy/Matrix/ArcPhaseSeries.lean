import Entropy.Matrix.ArcPhaseUniform
namespace Entropy
noncomputable section
open Set MeasureTheory Filter Topology
set_option maxHeartbeats 800000
variable {d : ℝ}

theorem phaseGenerating (r : ℝ) (hd : |d| < 1) :
    HasSum (fun n : ℕ => (↑(arcF d * d^n) : ℂ) * phaseMoment r n)
      (arcPhase r d * phaseMoment r 0) := by
  have ht : ∀ t ∈ uIoc (-1:ℝ) 1, |t| ≤ 1 := by
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact fun _ h => abs_le.mpr ⟨h.1.le,h.2⟩
  have hf : 0 ≤ arcF d := Real.sqrt_nonneg _
  have hs := (summable_geometric_of_lt_one (abs_nonneg _) hd).mul_left (arcF d)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := -1) (b := 1)
    (F := fun (n : ℕ) (t : ℝ) => (↑(arcF d * d^n) : ℂ) * phaseDensity r n t)
    (f := fun t => arcPhase r t * (arcKernel 0 t (-d) : ℂ))
    (fun n t => arcF d * |d|^n * (arcF t)⁻¹)
    (fun n => ((intervalIntegrable_iff.mp (phaseDensityInt r n)).aestronglyMeasurable.const_mul _))
    (by
      intro n
      filter_upwards with t
      intro h
      have hp : 0 ≤ (arcF t)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      simp only [phaseDensity, arcDensity, norm_mul, arcPhase_norm, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf, abs_pow, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp
        (pow_le_one₀ (abs_nonneg _) (ht t h))) (by positivity))
    (Eventually.of_forall fun _ _ => hs.mul_right _)
    (by
      simp_rw [tsum_mul_right]
      exact arcInt.const_mul _)
    (by
      filter_upwards with t
      intro h
      have h' : ‖(↑(d*t) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (ht t h)) hd
      have hg := (hasSum_geometric_of_norm_lt_one h').mul_left
        (arcPhase r t * ↑(arcF d) * ↑((arcF t)⁻¹))
      convert hg using 1
      · ext1 n
        simp only [phaseDensity, arcDensity, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
        ring
      · simp only [arcKernel, pow_zero, one_mul, show arcF (-d) = arcF d by simp [arcF],
          show 1+t * -d = 1-d*t by ring, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_sub, Complex.ofReal_one, div_eq_mul_inv]
        ring)
  rw [phaseResolvent r (by rwa [abs_neg] : |-d| < 1), neg_neg] at h
  refine h.congr_fun ?_
  intro n
  rw [intervalIntegral.integral_const_mul, phaseMoment]

theorem phaseGeneratingClosed (r : ℝ) (hd : |d| ≤ 1) :
    HasSum (fun n : ℕ => phaseMoment r n * (↑(arcF d * d^n * arcF d^4) : ℂ))
      (phaseMoment r 0 * (arcPhase r d * ↑(arcF d^4))) := by
  rcases hd.eq_or_lt with he|he
  · have hz : arcF d = 0 := by unfold arcF; rw [← sq_abs d, he]; simp
    simp [hz]
  convert (phaseGenerating r he).mul_right (↑(arcF d^4) : ℂ) using 1
  · ext1 n
    simp only [Complex.ofReal_mul]
    ring
  · ring

end
end Entropy
