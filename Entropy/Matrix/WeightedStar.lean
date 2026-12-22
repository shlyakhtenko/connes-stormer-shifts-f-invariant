import Entropy.Matrix.ProductCompression

namespace Entropy
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {I : Type} [DecidableEq I] (d : I → ℝ)

def weightedStar (X : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => (d i : ℂ) / d j * conj (X j i)

omit [DecidableEq I] in
theorem weightedStar_add (X Y : Matrix I I ℂ) :
    weightedStar d (X+Y) = weightedStar d X + weightedStar d Y := by
  ext; simp [weightedStar,mul_add]

omit [DecidableEq I] in
theorem weightedStar_smul (z : ℂ) (X : Matrix I I ℂ) :
    weightedStar d (z • X) = conj z • weightedStar d X := by
  ext; simp [weightedStar,mul_left_comm]

theorem weightedStar_single (i j : I) (z : ℂ) :
    weightedStar d (single i j z) = ((d j : ℂ) / d i * conj z) • single j i 1 := by
  ext k l
  by_cases hk : j = k <;> by_cases hl : i = l <;>
    simp [weightedStar,single_apply,hk,hl]

variable (hd : ∀ i, d i ≠ 0)

include hd in
omit [DecidableEq I] in
theorem weightedStar_invol (X : Matrix I I ℂ) :
    weightedStar d (weightedStar d X) = X := by
  ext i j
  have h (k : I) : (d k : ℂ) ≠ 0 := by exact_mod_cast hd k
  simp only [weightedStar,of_apply,map_mul,map_div₀,Complex.conj_ofReal,starRingEnd_self_apply]
  field_simp [h]

include hd in
theorem weightedStar_one : weightedStar d 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp [weightedStar,hd]
  · simp [weightedStar,Matrix.one_apply,h,Ne.symm h]

variable [Fintype I]
omit [DecidableEq I] in
include hd in
theorem weightedStar_mul (X Y : Matrix I I ℂ) :
    weightedStar d (X*Y) = weightedStar d Y * weightedStar d X := by
  ext i j
  have h (k : I) : (d k : ℂ) ≠ 0 := by exact_mod_cast hd k
  simp only [weightedStar,of_apply,Matrix.mul_apply,map_sum,Finset.mul_sum,map_mul]
  apply Finset.sum_congr rfl
  intro k _
  field_simp [h]

variable {T : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (j : Matrix I I ℂ →⋆ₐ[ℂ] T) (ξ : H)
  (hp : ∀ i k, ⟪ξ,π (j (single i k 1)) ξ⟫_ℂ =
    if i = k then (d i : ℂ)^2 else 0)

include hp in
theorem word_inner (i k l m : I) :
    ⟪wordVector π j ξ i k,wordVector π j ξ l m⟫_ℂ =
      if i = l ∧ k = m then (d k : ℂ)^2 else 0 := by
  unfold wordVector
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one,
    ← ContinuousLinearMap.mul_apply,← map_mul,← map_mul]
  by_cases h : i = l
  · subst l; rw [single_mul_single_same,one_mul,hp]; simp
  · rw [single_mul_single_of_ne (1 : ℂ) k i l h,map_zero,map_zero]
    simp [h]

include hp hd in
theorem weighted_inner (X Y : Matrix I I ℂ) :
    ⟪π (j (weightedStar d X)) ξ,π (j (weightedStar d Y)) ξ⟫_ℂ =
      ⟪π (j Y) ξ,π (j X) ξ⟫_ℂ := by
  have he (a b : I) (z : ℂ) : π (j (single a b z)) ξ = z • wordVector π j ξ a b := by
    unfold wordVector
    rw [← ContinuousLinearMap.smul_apply,← map_smul,← map_smul,
      Matrix.smul_single,smul_eq_mul,mul_one]
  have hz : weightedStar d 0 = 0 := by ext; simp [weightedStar]
  induction X using Matrix.induction_on' with
  | h_zero => simp [hz]
  | h_add x y hx hy => simp only [weightedStar_add,map_add,ContinuousLinearMap.add_apply,
      inner_add_left,inner_add_right,hx,hy]
  | h_std_basis i k c =>
    induction Y using Matrix.induction_on' with
    | h_zero => simp [hz]
    | h_add x y hx hy => simp only [weightedStar_add,map_add,ContinuousLinearMap.add_apply,
        inner_add_left,inner_add_right,hx,hy]
    | h_std_basis l m z =>
      simp only [weightedStar_single,map_smul,ContinuousLinearMap.smul_apply,he,
        inner_smul_left,inner_smul_right,word_inner d π j ξ hp,map_mul,map_div₀,
        Complex.conj_ofReal,starRingEnd_self_apply,map_one,one_mul]
      have h (a : I) : (d a : ℂ) ≠ 0 := by exact_mod_cast hd a
      by_cases h₁ : i = l <;> by_cases h₂ : k = m <;>
        simp [h₁,h₂,eq_comm]
      field_simp [h]

end
end Entropy
