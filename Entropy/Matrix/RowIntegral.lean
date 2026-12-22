import Entropy.Matrix.RowGap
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

variable [Nonempty I] (hv : ‖v‖ = 1) (hu : ∀ j, siteUnit f j j ∈ B)

include hv hu in
theorem row_gap_sum {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∑ j, rowGap f v B j s =
      siteKernel f v B s - classicalKernel (siteMass f v) s := by
  have ht := div_pos (sub_pos.mpr hs.2) hs.1
  simp_rw [row_gap_formula f v B _ hs]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,siteKernel,max_eq_left ht.le,
    kernel_of_optimizer f v hv hs,optimizer_value f v hv ht,row_trace_inf f v B hu ht.le]
  ring

include hv hu in
theorem row_gap_integrable : IntegrableOn (rowGap f v B i) (Set.Ioo 0 1) := by
  have hc := classical_kernel_integrable (siteMass f v) (fun _ => sq_nonneg _)
  have hi := (kernel_integrable f v B hv).sub hc
  refine Integrable.mono' hi (row_gap_measurable f v B i).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (row_gap_nonneg f v B i hv hs),Pi.sub_apply,
    ← row_gap_sum f v B hv hu hs]
  exact single_le_sum (f := fun j => rowGap f v B j s)
    (fun j _ => row_gap_nonneg f v B j hv hs) (mem_univ i)

include hv hu in
theorem row_integral_scale :
    IntegrableOn (rowKernel f v B i) (Set.Ioo 0 1) ∧
    (∫ s in Set.Ioo 0 1, rowGap f v B i s) = ∫ s in Set.Ioo 0 1, rowKernel f v B i s := by
  rcases (show 0 ≤ siteMass f v i from sq_nonneg _).eq_or_lt with he|he
  · have hz : rowKernel f v B i = 0 := by
      funext s
      rw [rowKernel,row_inf_zero f v B i he.symm (le_max_right _ _)]
      simp [← he]
    simp [rowGap,hz]
    exact integrable_zero _ _ _
  · obtain ⟨heq,hiff⟩ := site_scale_formula (mul_pos
      (show 0 < (Fintype.card I : ℝ) by positivity) he) (rowKernel f v B i)
    exact ⟨hiff.mp (row_gap_integrable f v B i hv hu),heq⟩

include hv hu in
theorem row_integral_sum :
    (∫ s in Set.Ioo (0:ℝ) 1, ∑ j, rowKernel f v B j s) =
      siteDivergence f v B - (Real.log (Fintype.card I) - spectralSum (siteMass f v)) := by
  have hp : ∀ j, 0 ≤ siteMass f v j := fun _ => sq_nonneg _
  rw [integral_finsetSum _ (fun j _ => (row_integral_scale f v B j hv hu).1)]
  simp_rw [← (row_integral_scale f v B _ hv hu).2]
  rw [← integral_finsetSum _ (fun j _ => row_gap_integrable f v B j hv hu),
    ← classical_kernel_integral _ hp (mass_sum f v hv),siteDivergence,
    ← integral_sub (kernel_integrable f v B hv) (classical_kernel_integrable _ hp)]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hs => row_gap_sum f v B hv hu hs

end
end Entropy
