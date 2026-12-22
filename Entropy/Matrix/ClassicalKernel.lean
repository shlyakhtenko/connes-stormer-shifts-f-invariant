import Entropy.Matrix.GradientEntry

namespace Entropy
open MeasureTheory Set Finset
noncomputable section

theorem log_gain_integrable {d : ℝ} (hd : 0 < d) :
    IntegrableOn (logBound d) (Set.Icc 0 1) := by
  apply ContinuousOn.integrableOn_Icc
  unfold logBound
  exact ContinuousOn.div continuousOn_const (by fun_prop) fun _ hs => (reciprocal_pos hd hs).ne'

theorem log_gain_integral {d : ℝ} (hd : 0 < d) :
    ∫ s in Set.Ioo 0 1, logBound d s = Real.log d := by
  have he : ∀ s ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun u => Real.log (1+(d-1)*u))
      (logBound d s) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    simpa [logBound] using ((((hasDerivAt_id' s).const_mul (d-1)).const_add 1).log
      (reciprocal_pos hd hs).ne')
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt he
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (log_gain_integrable hd))]
  simp

variable {I : Type} [Fintype I] [Nonempty I] (p : I → ℝ)
  (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
local notation "d" => (Fintype.card I : ℝ)

def classicalKernel (s : ℝ) := ∑ i, p i * logBound (d * p i) s

include hp in
theorem gain_integrable (i : I) :
    IntegrableOn (fun s => p i * logBound (d * p i) s) (Set.Ioo 0 1) := by
  rcases (hp i).eq_or_lt with h|h
  · simp [← h]
  · exact ((log_gain_integrable (mul_pos (by positivity) h)).mono_set
      Set.Ioo_subset_Icc_self).const_mul _

include hp in
theorem classical_kernel_integrable :
    IntegrableOn (classicalKernel p) (Set.Ioo 0 1) :=
  integrable_finsetSum _ fun i _ => gain_integrable p hp i

include hp hsum in
theorem classical_kernel_integral :
    ∫ s in Set.Ioo 0 1, classicalKernel p s = Real.log d - spectralSum p := by
  have he (i : I) : (∫ s in Set.Ioo 0 1, p i * logBound (d * p i) s) =
      Real.log d * p i - Real.negMulLog (p i) := by
    rcases (hp i).eq_or_lt with h|h
    · simp [← h]
    · rw [integral_const_mul,log_gain_integral (mul_pos (by positivity) h),
        Real.log_mul (by positivity) h.ne',Real.negMulLog]
      ring
  unfold classicalKernel
  rw [integral_finsetSum _ (fun i _ => gain_integrable p hp i)]
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,hsum,mul_one,spectralSum]

end
end Entropy
