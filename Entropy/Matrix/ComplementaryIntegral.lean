import Entropy.Matrix.ComplementaryCost
import Entropy.Matrix.ReciprocalSite

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open MeasureTheory
variable [Nonempty I] (v : H) (hv : ‖v‖ = 1)
local notation "d" => (Fintype.card I : ℝ)^2

include hf hv in
theorem complementary_kernel (N : VonNeumannAlgebra H) (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    siteKernel f v (A ⊔ N) s + siteKernel f v (A ⊔ (A ⊔ N).commutant)
      (reciprocalSite d s) * reciprocalWeight d s ≤ logBound d s := by
  have hk : 0 < (Fintype.card I : ℝ) := by positivity
  have hp := reciprocal_inside (sq_pos_of_pos hk) hs
  have ht := div_pos (sub_pos.mpr hs.2) hs.1
  have h := complementary_inf f hf v hv (div_pos ht hk) N
  rw [div_mul_cancel₀ _ hk.ne',← reciprocal_parameter hk hs] at h
  unfold siteKernel
  rw [max_eq_left ht.le,max_eq_left (div_pos (sub_pos.mpr hp.2) hp.1).le]
  exact reciprocal_estimate (sq_pos_of_pos hk) hs h

include hf hv in
theorem complementary_divergence (N : VonNeumannAlgebra H) :
    siteDivergence f v (A ⊔ N) + siteDivergence f v (A ⊔ (A ⊔ N).commutant) ≤
      2 * Real.log (Fintype.card I) := by
  let B := A ⊔ N
  let L := A ⊔ B.commutant
  let g := fun s => siteKernel f v L (reciprocalSite d s) * reciprocalWeight d s
  have hd : 1 ≤ d := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hp := zero_lt_one.trans_le hd
  have hlog : IntegrableOn (logBound d) (Set.Ioo 0 1) :=
    (log_bound_integrable hd).mono_set Set.Ioo_subset_Icc_self
  have hg : IntegrableOn g (Set.Ioo 0 1) := by
    have hm : Measurable g := (Measurable.comp (kernel_measurable f v L)
      (show Measurable (reciprocalSite d) by unfold reciprocalSite; fun_prop)).mul
        (show Measurable (reciprocalWeight d) by unfold reciprocalWeight; fun_prop)
    apply Integrable.mono' hlog hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h₀ : 0 ≤ g s := mul_nonneg
      (kernel_bounds f v L hv _ (reciprocal_inside hp hs)).1
      (div_nonneg hp.le (sq_nonneg _))
    rw [Real.norm_eq_abs,abs_of_nonneg h₀]
    exact (le_add_of_nonneg_left (kernel_bounds f v B hv s hs).1).trans
      (complementary_kernel f hf v hv N s hs)
  have he := setIntegral_mono_on ((kernel_integrable f v B hv).add hg)
    hlog measurableSet_Ioo (complementary_kernel f hf v hv N)
  simp only [Pi.add_apply] at he
  rw [integral_add (kernel_integrable f v B hv) hg,log_bound_integral hd,Real.log_pow] at he
  unfold g at he
  rw [reciprocal_integral hp] at he
  simpa only [siteDivergence,Nat.cast_ofNat] using he

include hf hv in
theorem complementary_nonneg (N : VonNeumannAlgebra H) :
    0 ≤ traceConditional f v A N + traceConditional f v A (A ⊔ N).commutant := by
  unfold traceConditional
  linarith [complementary_divergence f hf v hv N]

end
end Entropy
