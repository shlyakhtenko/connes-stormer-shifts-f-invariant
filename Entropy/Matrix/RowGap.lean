import Entropy.Matrix.RowKernel
import Entropy.Matrix.SiteScale

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

variable (v : H)

open MeasureTheory
variable (B : VonNeumannAlgebra H) (i : I)

local notation "d" => (Fintype.card I : ℝ)

def rowGap (s : ℝ) := rowKernel f v B i (siteScale (d*siteMass f v i) s) *
    reciprocalWeight (d*siteMass f v i) s

theorem row_gap_nonneg (hv : ‖v‖ = 1) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ rowGap f v B i s := by
  have hp : 0 ≤ d * siteMass f v i := mul_nonneg (by positivity) (sq_nonneg _)
  rcases hp.eq_or_lt with he|he
  · simp [rowGap,reciprocalWeight,← he]
  have hh := reciprocal_inside he hs
  exact mul_nonneg (row_kernel_nonneg f v B i hv
    ⟨sub_pos.mpr hh.2,sub_lt_self _ hh.1⟩) (div_nonneg hp (sq_nonneg _))

theorem row_gap_measurable : Measurable (rowGap f v B i) := by
  unfold rowGap
  exact ((row_kernel_measurable f v B i).comp
    (by unfold siteScale reciprocalSite; fun_prop)).mul
    (by unfold reciprocalWeight; fun_prop)

theorem row_gap_formula [Nonempty I] {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    rowGap f v B i s = (siteMass f v i *
      (1 - optimalWeight d (siteMass f v i) ((1-s)/s)) -
       rowInf f v B i (((1-s)/s)/d)) / (s*(1-s)) := by
  have hd : 0 < d := by positivity
  have hp : 0 ≤ siteMass f v i := sq_nonneg _
  have ht := div_pos (sub_pos.mpr hs.2) hs.1
  rcases hp.eq_or_lt with h|h
  · rw [row_inf_zero f v B i h.symm (div_pos ht hd).le]
    simp [rowGap,reciprocalWeight,← h]
  let p := siteMass f v i
  have h₀ := mul_pos hd h
  have h₁ := hs.1
  have h₂ := sub_pos.mpr hs.2
  have h₃ := reciprocal_pos h₀ (Set.Ioo_subset_Icc_self hs)
  have he : siteScale (d*p) s = optimalWeight d p ((1-s)/s) := by
    rw [siteScale,reciprocal_sub h₀ hs,optimalWeight,
      show (1-s)/s+d*p = (1+(d*p-1)*s)/s by field_simp; ring,div_div_eq_mul_div]
  have hr : p * ((1-siteScale (d*p) s)/siteScale (d*p) s) = (1-s)/s/d := by
    rw [siteScale,sub_sub_cancel,reciprocal_sub h₀ hs,reciprocalSite,
      div_div_div_cancel_right₀ h₃.ne']
    unfold p
    field_simp
  have hw : siteScale (d*p) s * (1-siteScale (d*p) s) =
      s*(1-s)*reciprocalWeight (d*p) s := by
    rw [siteScale,sub_sub_cancel,reciprocal_sub h₀ hs,reciprocalSite,reciprocalWeight,
      div_mul_div_comm,pow_two,← mul_div_assoc]
    congr 1
    ring
  have hw' : reciprocalWeight (d*p) s ≠ 0 := (div_pos h₀ (sq_pos_of_pos h₃)).ne'
  unfold rowGap rowKernel
  rw [hr,max_eq_left (div_pos ht hd).le,hw,← div_div _ _ (reciprocalWeight (d*p) s),
    div_mul_cancel₀ _ hw',he]

end
end Entropy
