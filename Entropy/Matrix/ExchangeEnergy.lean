import Entropy.Matrix.DirectedIntegral

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem entry_adjoint (i k : I) (x : H →L[ℂ] H) :
    star (siteEntry f i k x) = siteEntry f k i (star x) := by
  simp only [siteEntry,star_sum,star_mul,site_unit_star,mul_assoc]

theorem entry_times (i k : I) (x y : H →L[ℂ] H) :
    ∑ j, siteEntry f i j x * siteEntry f j k y = siteEntry f i k (x*y) := by
  have he (j : I) : siteEntry f i j x * siteEntry f j k y =
      ∑ a, siteUnit f a i * x * siteUnit f j j * y * siteUnit f k a := by
    conv_lhs => lhs; rw [siteEntry]
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_assoc (siteUnit f a i * x),site_entry_left]
    simp only [mul_assoc]
  simp_rw [he]
  rw [Finset.sum_comm]
  unfold siteEntry
  apply sum_congr rfl
  intro a _
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum,site_unit_sum,mul_one]
  simp only [mul_assoc]

theorem entry_energy (v : H) (x : H →L[ℂ] H) :
    ∑ i, ∑ k, ‖siteEntry f k i x v‖ ^ 2 =
      ∑ i, ∑ k, ‖x (siteUnit f i k v)‖ ^ 2 := by
  apply sum_congr rfl
  intro i _
  have he := entry_form f v i i (star x * x)
  rw [← entry_times,map_sum] at he
  have hh : ∑ k, ⟪siteEntry f k i x v,siteEntry f k i x v⟫_ℂ =
      ∑ k, ⟪x (siteUnit f i k v),x (siteUnit f i k v)⟫_ℂ := by
    simp only [← entry_adjoint] at he
    simpa only [vecForm,LinearMap.coe_mk,AddHom.coe_mk,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] using he
  simp only [inner_self_eq_norm_sq_to_K] at hh
  exact_mod_cast hh

theorem exchange_pairing (v : H) (x y : H →L[ℂ] H)
    (hc : ∀ i k, Commute (siteEntry f i k y) (star x)) :
    ∑ i, ∑ k, ⟪siteEntry f k i (star y) v,star x (siteUnit f i k v)⟫_ℂ =
      ⟪x v,y v⟫_ℂ := by
  have he : ∑ i, ∑ k, siteEntry f i k y * star x * siteUnit f i k = star x * y := by
    simp_rw [(hc _ _).eq,mul_assoc,← (site_entry_commutes f _ _ _ _ y).eq]
    simp only [← Finset.mul_sum,site_reconstruct]
  have hh := congrArg (vecForm v) he
  simp only [map_sum] at hh
  simp only [vecForm,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  rw [← entry_adjoint,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.star_eq_adjoint]

end
end Entropy
