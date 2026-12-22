import Entropy.Matrix.GraphTest

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


  (h : A ≤ N.commutant) (v u : H) (w : I → I → H) (a : ℝ)
  (hX : ∀ x ∈ A ⊔ N, (⟪x v,u⟫_ℂ).re +
    a * (∑ i, ∑ k, (⟪star x (siteUnit f i k v),w i k⟫_ℂ).re) = 0)

include hf h hX in
theorem graph_balance (i j : I) (n : H →L[ℂ] H) (hn : n ∈ N) :
    (⟪n u,siteUnit f i j v⟫_ℂ).re +
      a * (∑ k, (⟪siteUnit f j k (n v),w i k⟫_ℂ).re) = 0 := by
  have he := hX (star n * siteUnit f i j) ((A ⊔ N).mul_mem
    ((show N ≤ A ⊔ N from le_sup_right) (N.toStarSubalgebra.star_mem' hn))
    ((show A ≤ A ⊔ N from le_sup_left) (unit_mem_factor f hf i j)))
  have hc (b k : I) : star (star n * siteUnit f i j) * siteUnit f b k =
      (if b = i then siteUnit f j k else 0) * n := by
    rw [star_mul,star_star,site_unit_star,mul_assoc,mem_commutant_iff.mp
      (h (unit_mem_factor f hf b k)) n hn,← mul_assoc,site_unit_mul]
    simp only [@eq_comm I i b]
  simp only [← ContinuousLinearMap.mul_apply (star (star n * siteUnit f i j)),hc,
    ite_mul,zero_mul] at he
  have ht : (⟪(star n * siteUnit f i j) v,u⟫_ℂ).re = (⟪n u,siteUnit f i j v⟫_ℂ).re := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    exact inner_re_symm (𝕜 := ℂ) _ _
  rw [ht,Finset.sum_eq_single i] at he
  · simpa only [if_true,ContinuousLinearMap.mul_apply] using he
  · intro b _ hb
    simp [hb]
  · simp

include hf h hX in
theorem graph_equation (i j : I) :
    ‖(graphSpace N v u).starProjection (oneSlot true (siteUnit f i j v))‖ ^ 2 +
      a * (∑ k, (⟪siteUnit f j k (star (graphTest N v u) (siteUnit f i j v)),w i k⟫_ℂ).re) = 0 := by
  rw [graph_adjoint,← graph_second]
  apply graph_transfer N v u (fun b c => (⟪c,siteUnit f i j v⟫_ℂ).re +
    a * (∑ k, (⟪siteUnit f j k b,w i k⟫_ℂ).re) = 0) _ _ _
    (Submodule.starProjection_apply_mem _ _)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact graph_balance f hf h v u w a hX i j

end
end Entropy
