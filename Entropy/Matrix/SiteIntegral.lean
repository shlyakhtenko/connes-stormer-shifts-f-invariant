import Entropy.Matrix.SiteKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

open MeasureTheory Set
variable (v : H) (B : VonNeumannAlgebra H)

theorem log_bound_integrable {d : ℝ} (hd : 1 ≤ d) :
    IntegrableOn (logBound d) (Icc 0 1) := by
  apply ContinuousOn.integrableOn_Icc
  unfold logBound
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro s hs
  exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr hd) hs.1))

theorem log_bound_integral {d : ℝ} (hd : 1 ≤ d) :
    ∫ s in Ioo 0 1, logBound d s = Real.log d := by
  have he : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun u => Real.log (1+(d-1)*u))
      (logBound d s) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hp : 0 < 1+(d-1)*s := add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sub_nonneg.mpr hd) hs.1)
    simpa [logBound] using ((((hasDerivAt_id' s).const_mul (d-1)).const_add 1).log hp.ne')
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt he
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (log_bound_integrable hd))]
  simp

variable [Nonempty I]

theorem kernel_integrable (hv : ‖v‖ = 1) :
    IntegrableOn (siteKernel f v B) (Ioo 0 1) := by
  have hd : 1 ≤ (Fintype.card I : ℝ)^2 := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  refine Integrable.mono' ((log_bound_integrable hd).mono_set Ioo_subset_Icc_self)
    (kernel_measurable f v B).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  obtain ⟨hp,hu⟩ := kernel_bounds f v B hv s hs
  rwa [Real.norm_eq_abs,abs_of_nonneg hp]

theorem site_divergence_bounds (hv : ‖v‖ = 1) :
    0 ≤ siteDivergence f v B ∧ siteDivergence f v B ≤ 2 * Real.log (Fintype.card I) := by
  have hd : 1 ≤ (Fintype.card I : ℝ)^2 := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  constructor
  · exact setIntegral_nonneg measurableSet_Ioo fun s hs => (kernel_bounds f v B hv s hs).1
  · have he := setIntegral_mono_on (kernel_integrable f v B hv)
      ((log_bound_integrable hd).mono_set Ioo_subset_Icc_self) measurableSet_Ioo
      fun s hs => (kernel_bounds f v B hv s hs).2
    rw [log_bound_integral hd,Real.log_pow] at he
    simpa [siteDivergence] using he

theorem site_divergence_mono (hv : ‖v‖ = 1) {L : VonNeumannAlgebra H} (h : B ≤ L) :
    siteDivergence f v B ≤ siteDivergence f v L :=
  setIntegral_mono_on (kernel_integrable f v B hv) (kernel_integrable f v L hv)
    measurableSet_Ioo (kernel_anti f v B h)

def traceConditional (A N : VonNeumannAlgebra H) :=
  Real.log (Fintype.card I) - siteDivergence f v (A ⊔ N)

theorem trace_conditional_anti (hv : ‖v‖ = 1) (A : VonNeumannAlgebra H)
    {N L : VonNeumannAlgebra H} (h : N ≤ L) :
    traceConditional f v A L ≤ traceConditional f v A N :=
  sub_le_sub_left (site_divergence_mono f v _ hv (sup_le_sup le_rfl h)) _

theorem trace_conditional_bounds (hv : ‖v‖ = 1) (A N : VonNeumannAlgebra H) :
    -Real.log (Fintype.card I) ≤ traceConditional f v A N ∧
      traceConditional f v A N ≤ Real.log (Fintype.card I) := by
  obtain ⟨hl,hu⟩ := site_divergence_bounds f v (A ⊔ N) hv
  unfold traceConditional
  constructor <;> linarith

end
end Entropy
