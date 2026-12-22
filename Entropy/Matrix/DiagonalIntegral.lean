import Entropy.Matrix.RelativeCost
import Entropy.Matrix.RowIntegral

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open MeasureTheory
variable (v : H) (B : VonNeumannAlgebra H) (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
  (hv : ‖v‖ = 1) (hu : ∀ i, siteUnit f i i ∈ B)

theorem relative_kernel_congr {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (he : ∀ x ∈ B, ψ x = φ x) : relativeKernel v B ψ = relativeKernel v B φ := by
  have h (t : ℝ) : relativeInf v B ψ t = relativeInf v B φ t := by
    unfold relativeInf
    congr 1
    apply Set.image_congr
    intro x hx
    rw [relativeCost,relativeCost,he _ (B.mul_mem hx (B.toStarSubalgebra.star_mem' hx))]
  funext s
  simp only [relativeKernel,h]

theorem diagonal_expansion (x : H →L[ℂ] H) :
    diagonalReference f v x = ∑ i, (siteMass f v i : ℂ) * vecForm v (siteEntry f i i x) := by
  simp only [diagonalReference,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    entry_form,Finset.mul_sum]
  rfl

variable [Nonempty I]

include hf in
omit [Nonempty I] in
theorem diagonal_reference_eq (h : A ≤ N.commutant)
    (hd : ∀ i j, i ≠ j → vecForm v (siteUnit f i j) = 0)
    (hp : ∀ x ∈ A, ∀ y ∈ N, ψ (x*y) = vecForm v x * vecForm v y)
    (x : H →L[ℂ] H) (hx : x ∈ A ⊔ N) : ψ x = diagonalReference f v x := by
  rw [diagonal_expansion]
  conv_lhs => rw [← site_reconstruct f x,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_sum,sum_eq_single i]
  · rw [hp _ (unit_mem_factor f hf i i) _ (entry_mem_conditioning f hf h i i x hx),mass_form]
  · intro j _ hj
    rw [hp _ (unit_mem_factor f hf i j) _ (entry_mem_conditioning f hf h i j x hx),
      hd i j (Ne.symm hj),zero_mul]
  · simp

include hv hu in
theorem diagonal_kernel {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    relativeKernel v B (diagonalReference f v) s = ∑ i, rowKernel f v B i s := by
  have ht := div_pos (sub_pos.mpr hs.2) hs.1
  have hp (i : I) : 0 ≤ siteMass f v i * ((1-s)/s) := mul_nonneg (sq_nonneg _) ht.le
  simp only [relativeKernel,diagonal_inf f v B hu ht.le,rowKernel,max_eq_left (hp _),
    ← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,mass_sum f v hv,one_mul]

include hv hu in
theorem diagonal_integral :
    IntegrableOn (relativeKernel v B (diagonalReference f v)) (Set.Ioo 0 1) ∧
    relativeIntegral v B (diagonalReference f v) =
      siteDivergence f v B - (Real.log (Fintype.card I) - spectralSum (siteMass f v)) := by
  have he : relativeKernel v B (diagonalReference f v) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun s => ∑ i, rowKernel f v B i s :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => diagonal_kernel f v B hv hu hs
  constructor
  · exact Integrable.congr (integrable_finsetSum _ fun i _ =>
      (row_integral_scale f v B i hv hu).1) he.symm
  · exact (integral_congr_ae he).trans (row_integral_sum f v B hv hu)

end
end Entropy
