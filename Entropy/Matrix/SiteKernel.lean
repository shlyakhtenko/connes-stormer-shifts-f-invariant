import Entropy.Matrix.SiteInfimum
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

def siteKernel (s : ℝ) : ℝ :=
  ((1-s) - siteInf f v B (max ((1-s)/s) 0)) / (s*(1-s))

def siteDivergence := ∫ s in Ioo (0:ℝ) 1, siteKernel f v B s

def logBound (d s : ℝ) : ℝ := (d-1) / (1+(d-1)*s)

theorem site_inf_mono : Monotone (fun t : ℝ => siteInf f v B (max t 0)) := by
  intro t u h
  refine le_site_inf f v B fun x hx => (site_inf_le f v B (le_max_right t 0) x hx).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (max_le_max h le_rfl)
    (trace_energy_nonneg f v _))

theorem kernel_measurable : Measurable (siteKernel f v B) := by
  have hm := (site_inf_mono f v B).measurable.comp
    (show Measurable (fun s : ℝ => (1-s)/s) by fun_prop)
  exact ((measurable_const.sub measurable_id).sub hm).div
    (measurable_id.mul (measurable_const.sub measurable_id))

theorem kernel_anti {L : VonNeumannAlgebra H} (h : B ≤ L) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    siteKernel f v B s ≤ siteKernel f v L s :=
  div_le_div_of_nonneg_right
    (sub_le_sub_left (site_inf_anti f v B (le_max_right _ _) h) _)
    (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))

theorem kernel_bounds [Nonempty I] (hv : ‖v‖ = 1) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 ≤ siteKernel f v B s ∧ siteKernel f v B s ≤ logBound (Fintype.card I ^ 2 : ℝ) s := by
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  have ht : 0 < (1-s)/s := by positivity
  let d := (Fintype.card I : ℝ)^2
  have hd : 0 < d := by positivity
  have hd' : 0 < 1 + (d-1)*s := by nlinarith
  unfold siteKernel
  rw [max_eq_left ht.le]
  constructor
  · apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    apply (site_inf_ceiling f v B hv ht.le).trans
    rw [div_le_iff₀ (by positivity)]
    field_simp
    exact le_of_eq (by ring)
  · apply (div_le_div_of_nonneg_right
      (sub_le_sub_left (site_inf_floor f v B hv ht.le) (1-s))
      (show 0 ≤ s*(1-s) by positivity)).trans
    change ((1-s) - (1-s)/s / ((1-s)/s+d)) / (s*(1-s)) ≤ (d-1)/(1+(d-1)*s)
    rw [show (1-s)/s+d = (1+(d-1)*s)/s by field_simp; ring,div_div_div_cancel_right₀ hp.ne']
    apply le_of_eq
    rw [div_eq_div_iff (mul_pos hp hq).ne' hd'.ne',sub_mul,div_mul_cancel₀ _ hd'.ne']
    ring

end
end Entropy
