import Entropy.Matrix.ClassicalKernel

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open MeasureTheory
variable [Nonempty I] (v : H) (hv : ‖v‖ = 1) (h : A ≤ N.commutant)

theorem weight_kernel {p d s : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    p * logBound (d*p) s =
      ((1-s)*p - p*(1-optimalWeight d p ((1-s)/s))) / (s*(1-s)) := by
  have h₁ := hs.1
  have h₂ := sub_pos.mpr hs.2
  have hd' : 0 < 1+(d*p-1)*s := by nlinarith [mul_nonneg (mul_nonneg hd.le hp) h₁.le]
  unfold optimalWeight logBound
  rw [show (1-s)/s + d*p = (1+(d*p-1)*s)/s by field_simp; ring,div_div_eq_mul_div]
  generalize hx : 1+(d*p-1)*s = u at *
  field_simp
  rw [← hx]
  ring

include hv in
theorem kernel_of_optimizer {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    classicalKernel (siteMass f v) s =
      ((1-s) - siteCost f v ((1-s)/s) (siteOptimizer f v ((1-s)/s))) / (s*(1-s)) := by
  rw [optimizer_value f v hv (div_pos (sub_pos.mpr hs.2) hs.1)]
  unfold classicalKernel
  have he (i : I) := weight_kernel (show 0 < (Fintype.card I : ℝ) by positivity)
    (show 0 ≤ siteMass f v i from sq_nonneg _) hs
  simp_rw [he]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,mass_sum f v hv,mul_one]

include hf hv in
theorem kernel_comparison {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    classicalKernel (siteMass f v) s ≤ siteKernel f v (A ⊔ N) s := by
  have ht := div_pos (sub_pos.mpr hs.2) hs.1
  rw [kernel_of_optimizer f v hv hs,siteKernel,max_eq_left ht.le]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (site_inf_le f v (A ⊔ N) ht.le _ ((show A ≤ A ⊔ N from le_sup_left)
      (optimizer_mem f v hf _))) _) (mul_pos hs.1 (sub_pos.mpr hs.2)).le

include hf hv h in
theorem kernel_eq_iff {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    classicalKernel (siteMass f v) s = siteKernel f v (A ⊔ N) s ↔ diagonalProduct f v N := by
  have ht := div_pos (sub_pos.mpr hs.2) hs.1
  rw [kernel_of_optimizer f v hv hs,siteKernel,max_eq_left ht.le,
    div_left_inj' (mul_pos hs.1 (sub_pos.mpr hs.2)).ne',sub_right_inj,eq_comm]
  exact optimizer_iff f hf v h ht

include hf hv h in
theorem conditional_mass :
    traceConditional f v A N ≤ spectralSum (siteMass f v) ∧
      (traceConditional f v A N = spectralSum (siteMass f v) ↔ diagonalProduct f v N) := by
  have hp : ∀ i, 0 ≤ siteMass f v i := fun i => sq_nonneg _
  have he := classical_kernel_integral _ hp (mass_sum f v hv)
  have hc := classical_kernel_integrable _ hp
  have hk := kernel_integrable f v (A ⊔ N) hv
  have hh : ∀ᵐ s ∂volume.restrict (Set.Ioo (0:ℝ) 1),
      classicalKernel (siteMass f v) s ≤ siteKernel f v (A ⊔ N) s :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => kernel_comparison f hf v hv hs
  unfold traceConditional siteDivergence
  constructor
  · rw [sub_le_comm,← he]
    exact integral_mono_ae hc hk hh
  have hs (a b c : ℝ) : a-b = c ↔ a-c = b := by constructor <;> intro <;> linarith
  rw [hs,← he,integral_eq_iff_of_ae_le hc hk hh]
  constructor
  · intro ha
    haveI : NeZero (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
      ⟨by simp [Measure.restrict_eq_zero,Real.volume_Ioo]⟩
    obtain ⟨s,hs,heq⟩ := ((ae_restrict_mem measurableSet_Ioo).and ha).exists
    exact (kernel_eq_iff f hf v hv h hs).mp heq
  · intro hd
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => (kernel_eq_iff f hf v hv h hs).mpr hd

end
end Entropy
