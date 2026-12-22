import Entropy.Matrix.WeightedProduct

namespace Entropy
open Matrix VonNeumannAlgebra MeasureTheory
open scoped Kronecker InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1300000
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
  {A N C : VonNeumannAlgebra H}
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hf : representsFactor A f)
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hg : representsFactor N g)
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hj : representsFactor (A ⊔ N) j) (ht : ∀ X Y, j (X ⊗ₖ Y) = f X * g Y)
  (v : H) (hv : ‖v‖ = 1) (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant)


include hf hg hj ht hv h hc in
theorem independent_chain_diagonal (hi : independentSites v N C)
    (hd : ∀ a b, a ≠ b → vecForm v (siteUnit g a b) = 0) :
    traceConditional j v (A ⊔ N) C =
      spectralSum (siteMass g v) + traceConditional f v A (N ⊔ C) := by
  have ha : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  obtain ⟨z,_,hp⟩ := trace_product f hf ha v hv
  let ψ := productForm f v z
  have he := (trace_reference_integral f hf v hv ha ψ hp).2
  let q := fun p : I × J => siteMass g v p.2 / Fintype.card I
  have hn : ∀ p, 0 ≤ q p := fun _ => div_nonneg (sq_nonneg _) (by positivity)
  have hs : ∀ p, 0 < siteMass j v p → 0 < q p :=
    fun p h₁ => div_pos (joint_site_support f g j ht v p h₁) (by positivity)
  have h₀ (X) (y) (hy : y ∈ N) : ψ (f X * y) = siteTrace I X * vecForm v y :=
    hp X y ((show N ≤ N ⊔ C from le_sup_left) hy)
  have hk (p r : I × J) (y) (hy : y ∈ C) :
      ψ (siteUnit j p r * y) = (if p = r then (q p : ℂ) else 0) * vecForm v y := by
    rw [← show ψ (siteUnit j p r) = (if p = r then (q p : ℂ) else 0) from
      joint_reference_unit f g hg j ht v hd ψ h₀ p r]
    obtain ⟨i,a⟩ := p
    obtain ⟨k,b⟩ := r
    rw [joint_site_unit f g j ht,mul_assoc]
    have hu := unit_mem_factor g hg a b
    have hm : siteUnit g a b * y ∈ N ⊔ C :=
      (N ⊔ C).mul_mem ((show N ≤ N ⊔ C from le_sup_left) hu)
        ((show C ≤ N ⊔ C from le_sup_right) hy)
    change productForm f v z (f (single i k 1) * (siteUnit g a b * y)) =
      productForm f v z (f (single i k 1) * siteUnit g a b) * vecForm v y
    rw [hp _ _ hm,hp _ _ ((show N ≤ N ⊔ C from le_sup_left) hu),hi _ hu _ hy,mul_assoc]
  have hm := weighted_product_integral j hj v hv hc ψ q hn hs hk
  unfold q at hm
  rw [joint_log_sum f g j ht v hv,Fintype.card_prod,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),sup_assoc,he] at hm
  unfold traceConditional
  rw [sup_assoc,Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  linarith

end
end Entropy
