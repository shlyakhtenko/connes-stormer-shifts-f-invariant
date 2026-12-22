import Entropy.Matrix.InfimumDuality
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
theorem reciprocal_identity {d s : ℝ} (hd : 0 < d) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    {a b : ℝ} (h : a+b = 1) :
    ((1-s)-a)/(s*(1-s)) +
      ((1-reciprocalSite d s)-b)/(reciprocalSite d s*(1-reciprocalSite d s)) *
        reciprocalWeight d s = logBound d s := by
  have hp := reciprocal_pos hd (Set.Ioo_subset_Icc_self hs)
  have h₁ := hs.1
  have h₂ := sub_pos.mpr hs.2
  have hw : reciprocalSite d s*(1-reciprocalSite d s) = s*(1-s)*reciprocalWeight d s := by
    rw [reciprocal_sub hd hs,reciprocalSite,reciprocalWeight,div_mul_div_comm,pow_two,← mul_div_assoc]
    congr 1
    ring
  have hw' : reciprocalWeight d s ≠ 0 := (div_pos hd (sq_pos_of_pos hp)).ne'
  rw [hw,← div_div _ _ (reciprocalWeight d s),div_mul_cancel₀ _ hw',← add_div]
  rw [show 1-s-a+(1-reciprocalSite d s-b) = 1-s-reciprocalSite d s by linarith]
  unfold logBound reciprocalSite
  rw [div_eq_div_iff (mul_pos h₁ h₂).ne' hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne']
  ring

local notation "d" => (Fintype.card I : ℝ)^2

include hf hv in
theorem complementary_kernel_eq (hn : A ≤ N.commutant) (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    siteKernel f v (A ⊔ N) s + siteKernel f v (A ⊔ (A ⊔ N).commutant)
      (reciprocalSite d s) * reciprocalWeight d s = logBound d s := by
  have hk : 0 < (Fintype.card I : ℝ) := by positivity
  have hp := reciprocal_inside (sq_pos_of_pos hk) hs
  have ht := div_pos (sub_pos.mpr hs.2) hs.1
  have h := complementary_inf_eq f hf v hv hn (div_pos ht hk)
  rw [div_mul_cancel₀ _ hk.ne',← reciprocal_parameter hk hs] at h
  unfold siteKernel
  rw [max_eq_left ht.le,max_eq_left (div_pos (sub_pos.mpr hp.2) hp.1).le]
  exact reciprocal_identity (sq_pos_of_pos hk) hs h


include hf hv in
theorem trace_duality (hn : A ≤ N.commutant) :
    traceConditional f v A N + traceConditional f v A (A ⊔ N).commutant = 0 := by
  let B := A ⊔ N
  let L := A ⊔ B.commutant
  have hd : 1 ≤ d := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hp := zero_lt_one.trans_le hd
  have hlog : IntegrableOn (logBound d) (Set.Ioo 0 1) :=
    (log_bound_integrable hd).mono_set Set.Ioo_subset_Icc_self
  have he : siteDivergence f v L = Real.log d - siteDivergence f v B := by
    unfold siteDivergence
    rw [← reciprocal_integral hp,← log_bound_integral hd,
      ← integral_sub hlog (kernel_integrable f v B hv)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    exact eq_sub_of_add_eq' (complementary_kernel_eq f hf v hv hn s hs)
  rw [Real.log_pow,Nat.cast_ofNat] at he
  change Real.log (Fintype.card I) - siteDivergence f v B +
    (Real.log (Fintype.card I) - siteDivergence f v L) = 0
  rw [he]
  ring

end
end Entropy
