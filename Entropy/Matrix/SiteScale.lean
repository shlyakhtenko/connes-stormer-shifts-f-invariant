import Entropy.Matrix.ReciprocalSite

namespace Entropy
open MeasureTheory Set
noncomputable section

def siteScale (d s : ℝ) := 1 - reciprocalSite d s

theorem site_scale_formula {d : ℝ} (hd : 0 < d) (g : ℝ → ℝ) :
    ((∫ s in Ioo (0:ℝ) 1, g (siteScale d s) * reciprocalWeight d s) =
      ∫ s in Ioo (0:ℝ) 1, g s) ∧
    (IntegrableOn (fun s => g (siteScale d s) * reciprocalWeight d s) (Ioo 0 1) ↔
      IntegrableOn g (Ioo 0 1)) := by
  have hc : ContinuousOn (siteScale d) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun _ hs => (reciprocal_pos hd hs).ne')
  have he : ∀ s ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1),
      HasDerivAt (siteScale d) (reciprocalWeight d s) s := by
    rw [min_eq_left zero_le_one,max_eq_right zero_le_one]
    intro s hs
    have hp := reciprocal_pos hd (Ioo_subset_Icc_self hs)
    have h := (((hasDerivAt_id' s).const_sub 1).div
      (((hasDerivAt_id' s).const_mul (d-1)).const_add 1) hp.ne').const_sub 1
    convert h using 1
    unfold reciprocalWeight
    ring
  have hp : ∀ s ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1), 0 ≤ reciprocalWeight d s :=
    fun _ _ => div_nonneg hd.le (sq_nonneg _)
  have h₀ : siteScale d 0 = 0 := by simp [siteScale,reciprocalSite]
  have h₁ : siteScale d 1 = 1 := by simp [siteScale,reciprocalSite]
  constructor
  · have hm := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hc he hp
    rw [h₀,h₁,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at hm
    exact hm
  · have hm := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g) hc he hp
    rw [h₀,h₁,intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one,
      intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one,
      integrableOn_Icc_iff_integrableOn_Ioo,integrableOn_Icc_iff_integrableOn_Ioo] at hm
    exact hm

end
end Entropy
