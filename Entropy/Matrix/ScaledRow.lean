import Entropy.Matrix.ReferenceIntegral

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

variable (v : H)

open MeasureTheory
variable (B : VonNeumannAlgebra H) (i : I)

variable (q : ℝ)

def scaledRow (s : ℝ) :=
  (siteMass f v i * (1-s) - rowInf f v B i (q * ((1-s)/s))) / (s*(1-s))

theorem scaled_row_formula {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hp : 0 < siteMass f v i) (hq : 0 < q) :
    scaledRow f v B i q s = siteMass f v i * logBound (siteMass f v i / q) s +
      rowKernel f v B i (siteScale (siteMass f v i/q) s) *
        reciprocalWeight (siteMass f v i/q) s := by
  let p := siteMass f v i
  let d := p / q
  have hd : 0 < d := div_pos hp hq
  have h₁ := hs.1
  have h₂ := sub_pos.mpr hs.2
  have h₃ := reciprocal_pos hd (Set.Ioo_subset_Icc_self hs)
  have hr : p * ((1-siteScale d s)/siteScale d s) = q*((1-s)/s) := by
    rw [siteScale,sub_sub_cancel,reciprocal_sub hd hs,reciprocalSite,div_div_div_cancel_right₀ h₃.ne']
    unfold d p
    field_simp
  have hw : siteScale d s * (1-siteScale d s) = s*(1-s)*reciprocalWeight d s := by
    rw [siteScale,sub_sub_cancel,reciprocal_sub hd hs,reciprocalSite,reciprocalWeight,
      div_mul_div_comm,pow_two,← mul_div_assoc]
    congr 1
    ring
  have hw' : reciprocalWeight d s ≠ 0 := (div_pos hd (sq_pos_of_pos h₃)).ne'
  unfold scaledRow rowKernel
  rw [hr,max_eq_left (mul_pos hq (div_pos h₂ h₁)).le,hw,← div_div _ _ (reciprocalWeight d s),
    div_mul_cancel₀ _ hw']
  have he : (siteScale d s - s)/(s*(1-s)) = logBound d s := by
    rw [siteScale,reciprocal_sub hd hs,logBound,div_eq_div_iff (mul_pos h₁ h₂).ne' h₃.ne',
      sub_mul,div_mul_cancel₀ _ h₃.ne']
    ring
  rw [← he]
  ring

variable [Nonempty I] (hv : ‖v‖ = 1) (hu : ∀ j, siteUnit f j j ∈ B)

include hv hu in
theorem scaled_row_integral (hq : 0 ≤ q) (hsupp : 0 < siteMass f v i → 0 < q) :
    IntegrableOn (scaledRow f v B i q) (Set.Ioo 0 1) ∧
    (∫ s in Set.Ioo 0 1, scaledRow f v B i q s) =
      siteMass f v i * Real.log (siteMass f v i / q) + ∫ s in Set.Ioo 0 1, rowKernel f v B i s := by
  rcases (show 0 ≤ siteMass f v i from sq_nonneg _).eq_or_lt with h|h
  · have he : scaledRow f v B i q =ᵐ[volume.restrict (Set.Ioo 0 1)] (0 : ℝ → ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [scaledRow,row_inf_zero f v B i h.symm
        (mul_nonneg hq (div_pos (sub_pos.mpr hs.2) hs.1).le)]
      simp [← h]
    have hz : rowKernel f v B i = 0 := by
      funext s
      rw [rowKernel,row_inf_zero f v B i h.symm (le_max_right _ _)]
      simp [← h]
    refine ⟨(integrable_zero _ _ _).congr he.symm,?_⟩
    rw [integral_congr_ae he,hz,← h]
    simp
  have hd := div_pos h (hsupp h)
  obtain ⟨hi,hh⟩ := site_scale_formula hd (rowKernel f v B i)
  have hk := hh.mpr (row_integral_scale f v B i hv hu).1
  have hl := ((log_gain_integrable hd).mono_set Set.Ioo_subset_Icc_self).const_mul (siteMass f v i)
  have he := (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))).mono
    (fun _ hs => scaled_row_formula f v B i q hs h (hsupp h))
  refine ⟨(hl.add hk).congr (Filter.EventuallyEq.symm he),?_⟩
  rw [integral_congr_ae he,integral_add hl hk,hi,integral_const_mul,log_gain_integral hd]

end
end Entropy
