import Entropy.Matrix.EigenProduct
import Entropy.Matrix.FactorCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}


theorem eigen_star_norm (ht : 0 < t) (hx : stateEigen M ξ t x) :
    ‖star x ξ‖ = Real.sqrt t * ‖x ξ‖ := by
  have h := hx.2 (star x) (M.toStarSubalgebra.star_mem' hx.1)
  change ⟪ξ,x (star x ξ)⟫_ℂ = (t:ℂ)*⟪ξ,star x (x ξ)⟫_ℂ at h
  simp only [ContinuousLinearMap.star_eq_adjoint] at h
  conv_lhs at h => rw [← ContinuousLinearMap.adjoint_inner_left x]
  conv_rhs at h => rw [ContinuousLinearMap.adjoint_inner_right x]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt ht.le,norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ),ContinuousLinearMap.star_eq_adjoint,h]
  exact Complex.re_ofReal_mul t _

theorem eigen_right_bound {s : ℝ} {y : H →L[ℂ] H}
    (ht : 0 < t) (hs : 0 < s) (hx : stateEigen M ξ t x) (hy : stateEigen M ξ s y) :
    ‖(x*y) ξ‖ ≤ (‖y‖ / Real.sqrt s)*‖x ξ‖ := by
  have h := (star y).le_opNorm (star x ξ)
  change ‖(star y*star x) ξ‖ ≤ ‖star y‖*‖star x ξ‖ at h
  rw [← star_mul,norm_star,eigen_star_norm M ξ (mul_pos ht hs) (eigen_multiply M ξ hx hy),
    eigen_star_norm M ξ ht hx,Real.sqrt_mul ht.le,mul_assoc,mul_left_comm ‖y‖] at h
  have k := le_of_mul_le_mul_left h (Real.sqrt_pos.mpr ht)
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr hs),mul_comm]
  exact k

end
end Entropy
