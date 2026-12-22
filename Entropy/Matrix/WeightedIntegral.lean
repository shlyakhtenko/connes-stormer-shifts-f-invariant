import Entropy.Matrix.ScaledRow

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

variable (v : H)

open MeasureTheory
variable [Nonempty I] (B : VonNeumannAlgebra H) (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
  (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, siteUnit f i i ∈ B)
  (he : ∀ x ∈ B, (ψ (x * star x)).re = ∑ i, q i * rowEnergy f v i x)

include he in
omit [Nonempty I] in
theorem weighted_cost (t : ℝ) (x : H →L[ℂ] H) (hx : x ∈ B) :
    relativeCost v ψ t x = ∑ i, rowCost f v i (q i * t) x := by
  simp only [relativeCost,he x hx,rowCost,Finset.sum_add_distrib,row_decomposition,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

include hu hq he in
theorem weighted_inf {t : ℝ} (ht : 0 ≤ t) :
    relativeInf v B ψ t = ∑ i, rowInf f v B i (q i * t) := by
  have hb (x : H →L[ℂ] H) (hx : x ∈ B) : 0 ≤ relativeCost v ψ t x := by
    rw [weighted_cost f v B ψ q he _ x hx]
    exact sum_nonneg fun i _ => add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (hq i) ht) (sum_nonneg fun _ _ => sq_nonneg _))
  unfold relativeInf
  apply le_antisymm
  · apply row_sum_inf f v B hu
    intro x hx
    rw [← weighted_cost f v B ψ q he t x hx]
    exact csInf_le ⟨0,by rintro _ ⟨y,hy,rfl⟩; exact hb y hy⟩ ⟨x,hx,rfl⟩
  · refine le_csInf ⟨_,0,B.zero_mem,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [weighted_cost f v B ψ q he _ x hx]
    exact sum_le_sum fun i _ => row_inf_le f v B i (mul_nonneg (hq i) ht) x hx

variable (hv : ‖v‖ = 1) (hs : ∀ i, 0 < siteMass f v i → 0 < q i)

include hu hq he hv in
theorem weighted_kernel {s : ℝ} (h : s ∈ Set.Ioo (0:ℝ) 1) :
    relativeKernel v B ψ s = ∑ i, scaledRow f v B i (q i) s := by
  rw [relativeKernel,weighted_inf f v B ψ q hq hu he (div_pos (sub_pos.mpr h.2) h.1).le]
  simp only [scaledRow,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,
    mass_sum f v hv,one_mul]

include hu hq he hv hs in
theorem weighted_integral :
    relativeIntegral v B ψ = siteDivergence f v B - Real.log (Fintype.card I) -
      ∑ i, siteMass f v i * Real.log (q i) := by
  have hl (i : I) : siteMass f v i * Real.log (siteMass f v i / q i) =
      -(Real.negMulLog (siteMass f v i)) - siteMass f v i * Real.log (q i) := by
    rcases (show 0 ≤ siteMass f v i from sq_nonneg _).eq_or_lt with h|h
    · simp [← h]
    rw [Real.log_div h.ne' (hs i h).ne',Real.negMulLog]
    ring
  have hi (i : I) := scaled_row_integral f v B i (q i) hv hu (hq i) (hs i)
  have hsum := row_integral_sum f v B hv hu
  rw [integral_finsetSum _ (fun i _ => (row_integral_scale f v B i hv hu).1)] at hsum
  unfold relativeIntegral
  rw [setIntegral_congr_fun measurableSet_Ioo
    (show Set.EqOn (relativeKernel v B ψ) (fun s => ∑ i, scaledRow f v B i (q i) s)
      (Set.Ioo 0 1) from fun _ h => weighted_kernel f v B ψ q hq hu he hv h),
    integral_finsetSum _ (fun i _ => (hi i).1)]
  simp_rw [(hi _).2,hl]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,hsum]
  unfold spectralSum
  ring

end
end Entropy
