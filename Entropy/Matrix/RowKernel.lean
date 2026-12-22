import Entropy.Matrix.RowCost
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

def rowKernel (s : ℝ) :=
  (siteMass f v i * (1-s) -
    rowInf f v B i (max (siteMass f v i * ((1-s)/s)) 0)) / (s*(1-s))

theorem row_inf_mono : Monotone (fun t : ℝ => rowInf f v B i (max t 0)) := by
  intro t u h
  change rowInf f v B i (max t 0) ≤ sInf (rowCost f v i (max u 0) '' (B : Set _))
  refine le_csInf ⟨_,0,B.zero_mem,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  apply (row_inf_le f v B i (le_max_right t 0) x hx).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (max_le_max h le_rfl)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem row_kernel_measurable : Measurable (rowKernel f v B i) := by
  have hm := (row_inf_mono f v B i).measurable.comp
    (show Measurable (fun s : ℝ => siteMass f v i * ((1-s)/s)) by fun_prop)
  exact ((measurable_const.mul (measurable_const.sub measurable_id)).sub hm).div
    (measurable_id.mul (measurable_const.sub measurable_id))

theorem row_inf_zero (hp : siteMass f v i = 0) {t : ℝ} (ht : 0 ≤ t) :
    rowInf f v B i t = 0 := by
  apply le_antisymm
  · apply (row_inf_le f v B i ht 0 B.zero_mem).trans
    unfold siteMass at hp
    simp [rowCost,rowEnergy,hp]
  · unfold rowInf
    refine le_csInf ⟨_,0,B.zero_mem,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    unfold rowCost rowEnergy
    positivity

theorem row_scalar (hv : ‖v‖ = 1) (s t : ℝ) :
    rowCost f v i t ((s:ℂ) • 1) = (1-s)^2 * siteMass f v i + t * s^2 := by
  have he := entry_form f v i i 1
  have hu : siteEntry f i i 1 = 1 := by simp [siteEntry,site_unit_mul,site_unit_sum]
  rw [hu,vecForm_one v hv] at he
  simp only [ContinuousLinearMap.one_apply,inner_self_eq_norm_sq_to_K] at he
  have hs : ∑ k, ‖siteUnit f i k v‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact he.symm
  have hh : v - (s:ℂ) • v = (↑(1-s) : ℂ) • v := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  simp only [rowCost,rowEnergy,star_smul,star_one,Complex.star_def,Complex.conj_ofReal,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,hh,map_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum,hs,mul_one,siteMass]

theorem row_kernel_nonneg (hv : ‖v‖ = 1) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ rowKernel f v B i s := by
  have ht := mul_nonneg (show 0 ≤ siteMass f v i from sq_nonneg _)
    (div_pos (sub_pos.mpr hs.2) hs.1).le
  rw [rowKernel,max_eq_left ht]
  apply div_nonneg _ (mul_pos hs.1 (sub_pos.mpr hs.2)).le
  apply sub_nonneg.mpr
  apply (row_inf_le f v B i ht _ (B.toStarSubalgebra.smul_mem B.one_mem (s:ℂ))).trans
  rw [row_scalar f v i hv]
  have hp := hs.1
  apply le_of_eq
  field_simp
  ring

end
end Entropy
