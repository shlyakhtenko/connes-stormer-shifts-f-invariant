import Entropy.Matrix.DiagonalIntegral

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open MeasureTheory Unitary
variable [Nonempty I] (v : H) (hv : ‖v‖ = 1) (h : A ≤ N.commutant)
  (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)

include hf h hv in
theorem trace_reference_integral
    (hp : ∀ X, ∀ y ∈ N, ψ (f X*y) = siteTrace I X * vecForm v y) :
    IntegrableOn (relativeKernel v (A ⊔ N) ψ) (Set.Ioo 0 1) ∧
      relativeIntegral v (A ⊔ N) ψ = siteDivergence f v (A ⊔ N) := by
  obtain ⟨z,hz⟩ := trace_root I
  have he (x : H →L[ℂ] H) (hx : x ∈ A ⊔ N) : ψ x = productForm f v z x := by
    apply product_unique f hf h _ _ _ _ hx
    intro i j y hy
    exact (hp _ _ hy).trans (product_factorizes f hf h v z (siteTrace I) hz
      (single i j 1) y hy).symm
  have hi (t : ℝ) : relativeInf v (A ⊔ N) ψ t = siteInf f v (A ⊔ N) t := by
    unfold relativeInf siteInf
    congr 1
    apply Set.image_congr
    intro x hx
    have hh := trace_energy_form f v z hz (star x)
    rw [star_star] at hh
    rw [relativeCost,siteCost,he _ ((A ⊔ N).mul_mem hx
      ((A ⊔ N).toStarSubalgebra.star_mem' hx)),hh,Complex.ofReal_re]
  have hk : relativeKernel v (A ⊔ N) ψ =ᵐ[volume.restrict (Set.Ioo 0 1)]
      siteKernel f v (A ⊔ N) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [relativeKernel,siteKernel,hi,max_eq_left (div_pos (sub_pos.mpr hs.2) hs.1).le]
  exact ⟨(kernel_integrable f v _ hv).congr hk.symm,integral_congr_ae hk⟩

set_option maxHeartbeats 900000 in
include hf h hv in
theorem marginal_reference_integral
    (hp : ∀ x ∈ A, ∀ y ∈ N, ψ (x*y) = vecForm v x * vecForm v y) :
    IntegrableOn (relativeKernel v (A ⊔ N) ψ) (Set.Ioo 0 1) ∧
      vonEntropy (vectorDensity f v hv) - relativeIntegral v (A ⊔ N) ψ =
        traceConditional f v A N := by
  let D := vectorDensity f v hv
  let U := eigenRotation D
  let e := (conjStarAlgAut ℂ (Matrix I I ℂ) U).symm
  let g := rechart f e
  have hg := rechart_factor f hf e
  have he (i j : I) : vecForm v (siteUnit g i j) =
      if i = j then (weights D i : ℂ) else 0 := rotated_unit f v hv i j
  have hw : siteMass g v = weights D := by
    funext i
    apply Complex.ofReal_injective
    rw [← mass_form,he,if_pos rfl]
  have hz (i j : I) (hij : i ≠ j) : vecForm v (siteUnit g i j) = 0 := by rw [he,if_neg hij]
  have hu (i : I) : siteUnit g i i ∈ A ⊔ N :=
    (show A ≤ A ⊔ N from le_sup_left) (unit_mem_factor g hg i i)
  have hk := relative_kernel_congr v (A ⊔ N) ψ (diagonal_reference_eq g hg v ψ h hz hp)
  obtain ⟨hi,hr⟩ := diagonal_integral g v (A ⊔ N) hv hu
  rw [hw] at hr
  rw [← rechart_conditional f hf v h e (site_trace_rotate U),hk]
  refine ⟨hi,?_⟩
  have hi' : relativeIntegral v (A ⊔ N) ψ = relativeIntegral v (A ⊔ N) (diagonalReference g v) := by
    rw [relativeIntegral,hk,relativeIntegral]
  rw [hi',hr]
  change spectralSum (weights D) - _ = Real.log (Fintype.card I) - siteDivergence g v (A ⊔ N)
  ring

include hf h hv in
theorem trace_reference_identity
    (hp : ∀ x ∈ A, ∀ y ∈ N, ψ (x*y) = vecForm v x * vecForm v y)
    (τ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (ht : ∀ X, ∀ y ∈ N, τ (f X*y) = siteTrace I X * vecForm v y) :
    vonEntropy (vectorDensity f v hv) - relativeIntegral v (A ⊔ N) ψ =
      Real.log (Fintype.card I) - relativeIntegral v (A ⊔ N) τ := by
  rw [(marginal_reference_integral f hf v hv h ψ hp).2,
    (trace_reference_integral f hf v hv h τ ht).2]
  rfl

include hf h hv in
theorem mutual_information_zero
    (hp : ∀ x ∈ A, ∀ y ∈ N, ψ (x*y) = vecForm v x * vecForm v y) :
    0 ≤ relativeIntegral v (A ⊔ N) ψ ∧
    (relativeIntegral v (A ⊔ N) ψ = 0 ↔ independentSites v A N) := by
  obtain ⟨hu,he⟩ := conditional_upper_iff f hf v hv h
  have hm := (marginal_reference_integral f hf v hv h ψ hp).2
  rw [← he]
  constructor
  · linarith
  · constructor <;> intro <;> linarith

end
end Entropy
