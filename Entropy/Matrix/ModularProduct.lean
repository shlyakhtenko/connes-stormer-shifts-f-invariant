import Entropy.Matrix.ModularLogIntegral

namespace Entropy
open Matrix VonNeumannAlgebra MeasureTheory
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] vpGroup vpSpace
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)
  (v : H) (hv : ‖v‖ = 1) (h : A ≤ N.commutant)

def productPositive (B : VonNeumannAlgebra H) (z : Matrix I I ℂ) :
    (vnData B).carrier →ₚ[ℂ] ℂ where
  toLinearMap := (productForm f v z).comp B.toStarSubalgebra.subtype.toLinearMap
  monotone' := by
    intro x y hxy
    change productForm f v z x.val ≤ productForm f v z y.val
    rw [← sub_nonneg,← map_sub]
    obtain ⟨a,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hxy)
    change 0 ≤ productForm f v z (y-x : B.toStarSubalgebra).val
    erw [ha]
    exact product_positive f v z a.val

variable [Nonempty I]

include hf hv h in
theorem modular_trace_value (z : Matrix I I ℂ)
    (hz : ∀ X, ∀ y ∈ N, productForm f v z (f X*y) = siteTrace I X * vecForm v y) :
    let ψ := productPositive f v (A ⊔ N) z
    IntegrableOn (modularLogKernel (A ⊔ N) v ψ) (Set.Ioo (0:ℝ) 1) ∧
    Real.log (Fintype.card I) - modularLogIntegral (A ⊔ N) v ψ = traceConditional f v A N := by
  intro ψ
  obtain ⟨hi,he⟩ := trace_reference_integral f hf v hv h _ hz
  obtain ⟨hi',he'⟩ := modular_log_integral_eq (A ⊔ N) v ψ hv (productForm f v z) (fun _ => rfl) hi
  refine ⟨hi',?_⟩
  rw [he',he]
  rfl

include hf hv h in
theorem modular_marginal_value (z : Matrix I I ℂ)
    (hz : ∀ x ∈ A, ∀ y ∈ N, productForm f v z (x*y) = vecForm v x * vecForm v y) :
    let ψ := productPositive f v (A ⊔ N) z
    IntegrableOn (modularLogKernel (A ⊔ N) v ψ) (Set.Ioo (0:ℝ) 1) ∧
    vonEntropy (vectorDensity f v hv) - modularLogIntegral (A ⊔ N) v ψ =
      traceConditional f v A N := by
  intro ψ
  obtain ⟨hi,he⟩ := marginal_reference_integral f hf v hv h _ hz
  obtain ⟨hi',he'⟩ := modular_log_integral_eq (A ⊔ N) v ψ hv (productForm f v z) (fun _ => rfl) hi
  exact ⟨hi',by rw [he',he]⟩

include hf hv h in
theorem modular_product_identity :
    ∃ z w : Matrix I I ℂ, productForm f v z 1 = 1 ∧ productForm f v w 1 = 1 ∧
      (∀ x ∈ A, ∀ y ∈ N, productForm f v z (x*y) = vecForm v x * vecForm v y) ∧
      (∀ X, ∀ y ∈ N, productForm f v w (f X*y) = siteTrace I X * vecForm v y) ∧
      let ψ := productPositive f v (A ⊔ N) z
      let τ := productPositive f v (A ⊔ N) w
      IntegrableOn (modularLogKernel (A ⊔ N) v ψ) (Set.Ioo (0:ℝ) 1) ∧
      IntegrableOn (modularLogKernel (A ⊔ N) v τ) (Set.Ioo (0:ℝ) 1) ∧
      vonEntropy (vectorDensity f v hv) - modularLogIntegral (A ⊔ N) v ψ =
        Real.log (Fintype.card I) - modularLogIntegral (A ⊔ N) v τ := by
  obtain ⟨z,hz,hp⟩ := marginal_product f hf h v hv
  obtain ⟨w,hw,ht⟩ := trace_product f hf h v hv
  obtain ⟨hi,he⟩ := modular_marginal_value f hf v hv h z hp
  obtain ⟨hj,hj'⟩ := modular_trace_value f hf v hv h w ht
  exact ⟨z,w,hz,hw,hp,ht,hi,hj,he.trans hj'.symm⟩

end
end Entropy
