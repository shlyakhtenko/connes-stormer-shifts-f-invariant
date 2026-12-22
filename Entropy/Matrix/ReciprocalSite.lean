import Entropy.Matrix.SiteIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Entropy
open MeasureTheory Set
noncomputable section

def reciprocalSite (d s : ℝ) := (1-s) / (1+(d-1)*s)
def reciprocalWeight (d s : ℝ) := d / (1+(d-1)*s)^2

variable {d s : ℝ}

theorem reciprocal_pos (hd : 0 < d) (hs : s ∈ Icc (0:ℝ) 1) : 0 < 1+(d-1)*s := by
  rcases hs with ⟨hl,hr⟩
  by_cases h : s = 0
  · simp [h]
  nlinarith [mul_pos hd (lt_of_le_of_ne hl (Ne.symm h))]

theorem reciprocal_inside (hd : 0 < d) (hs : s ∈ Ioo (0:ℝ) 1) :
    reciprocalSite d s ∈ Ioo (0:ℝ) 1 := by
  have hp := reciprocal_pos hd (Ioo_subset_Icc_self hs)
  exact ⟨div_pos (sub_pos.mpr hs.2) hp,(div_lt_iff₀ hp).mpr (by nlinarith [mul_pos hd hs.1])⟩

theorem reciprocal_integral (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ s in Ioo (0:ℝ) 1, g (reciprocalSite d s) * reciprocalWeight d s) =
      ∫ s in Ioo (0:ℝ) 1, g s := by
  have hc : ContinuousOn (reciprocalSite d) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (reciprocal_pos hd hs).ne'
  have he : ∀ s ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1),
      HasDerivAt (reciprocalSite d) (-reciprocalWeight d s) s := by
    rw [min_eq_left zero_le_one,max_eq_right zero_le_one]
    intro s hs
    have hp := reciprocal_pos hd (Ioo_subset_Icc_self hs)
    have h := ((hasDerivAt_id' s).const_sub 1).div
      (((hasDerivAt_id' s).const_mul (d-1)).const_add 1) hp.ne'
    convert h using 1
    unfold reciprocalWeight
    ring
  have hm := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := g) (f' := fun s => -reciprocalWeight d s) hc he
    (fun s _ => neg_nonpos.mpr (div_nonneg hd.le (sq_nonneg _)))
  rw [show reciprocalSite d 0 = 1 by simp [reciprocalSite],
    show reciprocalSite d 1 = 0 by simp [reciprocalSite],intervalIntegral.integral_symm 0 1,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at hm
  simpa only [Function.comp_apply,mul_neg,integral_neg,neg_inj] using hm

theorem reciprocal_sub (hd : 0 < d) (hs : s ∈ Ioo (0:ℝ) 1) :
    1 - reciprocalSite d s = d*s / (1+(d-1)*s) := by
  have hp := reciprocal_pos hd (Ioo_subset_Icc_self hs)
  unfold reciprocalSite
  rw [eq_div_iff hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne']
  ring

theorem reciprocal_parameter {k : ℝ} (hk : 0 < k) (hs : s ∈ Ioo (0:ℝ) 1) :
    (1 - reciprocalSite (k^2) s) / reciprocalSite (k^2) s = ((1-s)/s/k)⁻¹*k := by
  have hp := reciprocal_pos (sq_pos_of_pos hk) (Ioo_subset_Icc_self hs)
  have h₁ := hs.1
  have h₂ := sub_pos.mpr hs.2
  rw [reciprocal_sub (sq_pos_of_pos hk) hs,reciprocalSite,div_div_div_cancel_right₀ hp.ne']
  field_simp

theorem reciprocal_estimate (hd : 0 < d) (hs : s ∈ Ioo (0:ℝ) 1)
    {a b : ℝ} (h : 1 ≤ a+b) :
    ((1-s)-a)/(s*(1-s)) +
      ((1-reciprocalSite d s)-b)/(reciprocalSite d s*(1-reciprocalSite d s)) *
        reciprocalWeight d s ≤ logBound d s := by
  have hp := reciprocal_pos hd (Ioo_subset_Icc_self hs)
  have h₁ := hs.1
  have h₂ := sub_pos.mpr hs.2
  have hw : reciprocalSite d s*(1-reciprocalSite d s) = s*(1-s)*reciprocalWeight d s := by
    rw [reciprocal_sub hd hs,reciprocalSite,reciprocalWeight,div_mul_div_comm,pow_two,← mul_div_assoc]
    congr 1
    ring
  have hw' : reciprocalWeight d s ≠ 0 := (div_pos hd (sq_pos_of_pos hp)).ne'
  rw [hw,← div_div _ _ (reciprocalWeight d s),div_mul_cancel₀ _ hw',← add_div]
  apply (div_le_div_of_nonneg_right (show 1-s-a+(1-reciprocalSite d s-b) ≤
    1-s-reciprocalSite d s by linarith) (mul_pos h₁ h₂).le).trans
  unfold logBound reciprocalSite
  apply le_of_eq
  rw [div_eq_div_iff (mul_pos h₁ h₂).ne' hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne']
  ring

end
end Entropy
