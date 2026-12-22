import Entropy.Matrix.ProductCompression
import Entropy.Matrix.SpectralPair

namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {T : AlgebraData} {I H : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (j : Matrix I I ℂ →⋆ₐ[ℂ] T)
  (ω : T →L[ℂ] ℂ) (q : I → ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a)
  (hp : ∀ i k, ω (j (single i k 1)) = if i = k then q i else 0)

include hp in
theorem local_diagonal_trace (X : Matrix I I ℂ) :
    ω (j X) = (diagonal q * X).trace := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => rw [map_add,map_add,mul_add,trace_add,hX,hY]
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,hp,Matrix.mul_smul,trace_smul,trace_mul_single]
    by_cases h : i = k
    · subst k; simp
    · simp [h,Ne.symm h]

include hw hp in
theorem central_compression_commutes (a : H →L[ℂ] H) (X : Matrix I I ℂ)
    (hc : ∀ Y, ⟪ξ,a (π (j Y) ξ)⟫_ℂ = ⟪ξ,π (j Y) (a ξ)⟫_ℂ)
    (he : ∀ Y Z, ⟪π (j Y) ξ,π (j X) (π (j Z) ξ)⟫_ℂ = ⟪π (j Y) ξ,a (π (j Z) ξ)⟫_ℂ) :
    Commute (diagonal q) X := by
  have h (Y : Matrix I I ℂ) : ω (j (X * Y)) = ω (j (Y * X)) := by
    have h₁ := he 1 Y
    have h₂ := he (star Y) 1
    simp only [map_one,ContinuousLinearMap.one_apply] at h₁ h₂
    rw [map_star,map_star,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left] at h₂
    rw [← hw,← hw,map_mul,map_mul,map_mul,map_mul,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,h₁,h₂,hc]
  change diagonal q * X = X * diagonal q
  ext i k
  have ht := h (single k i 1)
  rw [local_diagonal_trace j ω q hp,local_diagonal_trace j ω q hp,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm (diagonal q * single k i 1),
    ← Matrix.mul_assoc,trace_mul_single,trace_mul_single] at ht
  simpa using ht

end
end Entropy
