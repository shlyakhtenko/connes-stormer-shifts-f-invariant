import Entropy.Matrix.NestedTrace

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] [Nonempty I]
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A C : VonNeumannAlgebra H} (hf : representsFactor A f)
  (v : H) (hv : ‖v‖ = 1) (h : A ≤ C.commutant)

include hf hv h in
theorem weighted_product_integral (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (q : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < siteMass f v i → 0 < q i)
    (hp : ∀ i j, ∀ y ∈ C, ψ (siteUnit f i j * y) =
      (if i = j then (q i : ℂ) else 0) * vecForm v y) :
    relativeIntegral v (A ⊔ C) ψ = siteDivergence f v (A ⊔ C) - Real.log (Fintype.card I) -
      ∑ i, siteMass f v i * Real.log (q i) := by
  refine weighted_integral f v (A ⊔ C) ψ q hq
    (fun i => (show A ≤ A ⊔ C from le_sup_left) (unit_mem_factor f hf i i)) ?_ hv hs
  intro x hx
  have hh : x * star x ∈ A ⊔ C :=
    (A ⊔ C).mul_mem hx ((A ⊔ C).toStarSubalgebra.star_mem' hx)
  conv_lhs => rw [← site_reconstruct f (x * star x),map_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [map_sum,sum_eq_single i]
  · rw [hp _ _ _ (entry_mem_conditioning f hf h i i _ hh),if_pos rfl,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      entry_form,Complex.re_sum,rowEnergy]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  · intro j _ hj
    rw [hp _ _ _ (entry_mem_conditioning f hf h i j _ hh),if_neg (Ne.symm hj),zero_mul]
  · simp

end
end Entropy
