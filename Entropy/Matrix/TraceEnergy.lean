import Entropy.Matrix.SiteProducts

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

def traceEnergy (v : H) (x : H →L[ℂ] H) : ℝ :=
  (∑ i, ∑ k, ‖x (siteUnit f i k v)‖ ^ 2) / Fintype.card I

theorem trace_energy_nonneg (v : H) (x : H →L[ℂ] H) : 0 ≤ traceEnergy f v x := by
  unfold traceEnergy
  positivity

theorem trace_energy_form (v : H) (z : Matrix I I ℂ)
    (hz : ∀ i j, (star z * z) i j = siteTrace I (single i j 1)) (x : H →L[ℂ] H) :
    productForm f v z (star x * x) = (traceEnergy f v x : ℂ) := by
  rw [product_expansion,traceEnergy,div_eq_inv_mul]
  push_cast
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [hz,entry_form]
    simp [siteTrace,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  · intro j _ h
    rw [hz]
    simp [siteTrace,trace_single_eq_of_ne i j _ (Ne.symm h)]
  · simp

theorem trace_energy_one [Nonempty I] (v : H) : traceEnergy f v 1 = ‖v‖ ^ 2 := by
  have h : ∀ i, ∑ k, ‖siteUnit f i k v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro i
    have e : (∑ k, ⟪siteUnit f i k v,siteUnit f i k v⟫_ℂ) = ⟪v,v⟫_ℂ := by
      conv_rhs => arg 3; rw [← ContinuousLinearMap.one_apply (R₁ := ℂ) v,← site_unit_sum f]
      rw [ContinuousLinearMap.sum_apply,inner_sum]
      apply sum_congr rfl
      intro k _
      rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
        site_unit_star,← ContinuousLinearMap.mul_apply,site_unit_mul,if_pos rfl]
    simp only [inner_self_eq_norm_sq_to_K] at e
    exact_mod_cast e
  simp only [traceEnergy,ContinuousLinearMap.one_apply,h,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem trace_dominates [Nonempty I] (v : H) (x : H →L[ℂ] H) :
    ‖x v‖ ^ 2 ≤ (Fintype.card I : ℝ) ^ 2 * traceEnergy f v x := by
  let w := fun i => x (siteUnit f i i v)
  have he : ∑ i, w i = x v := by
    rw [show (∑ i, w i) = x (∑ i, siteUnit f i i v) from (map_sum x _ _).symm,
      ← ContinuousLinearMap.sum_apply,site_unit_sum,ContinuousLinearMap.one_apply]
  calc
    _ = ‖∑ i, w i‖ ^ 2 := by rw [he]
    _ ≤ (∑ i, ‖w i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (Fintype.card I : ℝ) * ∑ i, ‖w i‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖w i‖)
    _ ≤ (Fintype.card I : ℝ) * ∑ i, ∑ k, ‖x (siteUnit f i k v)‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun i _ => single_le_sum (f := fun k => ‖x (siteUnit f i k v)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    _ = _ := by unfold traceEnergy; field_simp

end
end Entropy
