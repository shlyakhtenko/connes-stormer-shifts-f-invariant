import Entropy.Matrix.GraphBalance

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

  (hY : ∀ y ∈ N.commutant, (⟪y v,u⟫_ℂ).re -
    (∑ i, ∑ k, (⟪siteEntry f k i (star y) v,w i k⟫_ℂ).re) = 0)

include hf h hX hY in
theorem graph_vanish (ha : 0 < a) (i j : I) :
    (graphSpace N v u).starProjection (oneSlot true (siteUnit f i j v)) = 0 := by
  let y := graphTest N v u
  let b := fun s t => ‖(graphSpace N v u).starProjection (oneSlot true (siteUnit f s t v))‖ ^ 2
  have he : (∑ s, ∑ t, b s t) +
      a * (∑ s, ∑ k, (⟪siteEntry f k s (star y) v,w s k⟫_ℂ).re) = 0 := by
    simp only [siteEntry,ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply,
      sum_inner,Complex.re_sum,Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply sum_eq_zero
    intro s _
    rw [Finset.sum_comm (f := fun k t =>
      a * (⟪siteUnit f t k (star y (siteUnit f s t v)),w s k⟫_ℂ).re)]
    rw [← Finset.sum_add_distrib]
    apply sum_eq_zero
    intro t _
    rw [← Finset.mul_sum]
    exact graph_equation f hf h v u w a hX s t
  have hz := sub_eq_zero.mp (hY y (graph_test_mem N v u))
  rw [← hz] at he
  have hb : b i j ≤ ∑ s, ∑ t, b s t := by
    exact (single_le_sum (f := b i) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun s => ∑ t, b s t)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  have hle : b i j ≤ 0 := hb.trans (by
    have h₀ := mul_nonneg ha.le (graph_test_pos N v u)
    change 0 ≤ a * (⟪y v,u⟫_ℂ).re at h₀
    linarith)
  simpa [b] using le_antisymm hle (sq_nonneg _)

include hf h hX hY in
theorem graph_orthogonal (ha : 0 < a) : (⟪v,u⟫_ℂ).re = 0 := by
  have hv : (graphSpace N v u).starProjection (oneSlot true v) = 0 := by
    have he : ∑ i, siteUnit f i i v = v := by
      rw [← ContinuousLinearMap.sum_apply,site_unit_sum,ContinuousLinearMap.one_apply]
    refine (congrArg (fun z => (graphSpace N v u).starProjection (oneSlot true z)) he).symm.trans ?_
    simp only [map_sum]
    exact sum_eq_zero fun i _ => graph_vanish f hf h v u w a hX hY ha i i
  have hm := Submodule.starProjection_inner_eq_zero (K := graphSpace N v u)
    (oneSlot true v) _ (graph_mem N v u)
  rw [hv,sub_zero,slot_pair_left] at hm
  simpa [graphPair,slot_apply] using congrArg Complex.re hm

end
end Entropy
