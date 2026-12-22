import Entropy.Matrix.CentralizerFactor

namespace Entropy
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I]
  (j : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (N : VonNeumannAlgebra H) (hj : ∀ X, j X ∈ N)
  (hp : ∀ i, j (single i i 1) ∈ stateCentralizer N ξ)

include hj hp in
theorem diagonal_inner (a : H →L[ℂ] H) (ha : a ∈ N)
    (hc : ∀ i, Commute a (j (single i i 1))) (X : Matrix I I ℂ) :
    ⟪a ξ,j X ξ⟫_ℂ = ⟪a ξ,j (diagonal (diag X)) ξ⟫_ℂ := by
  have h (i k : I) (hne : i ≠ k) : ⟪a ξ,j (single i k 1) ξ⟫_ℂ = 0 := by
    let p := j (single i i 1)
    let y := j (single i k 1)
    have hl : p * y = y := by unfold p y; rw [← map_mul,single_mul_single_same,one_mul]
    have hr : y * p = 0 := by
      unfold p y
      rw [← map_mul,single_mul_single_of_ne (1 : ℂ) _ _ _ hne.symm,map_zero]
    have hstar : star p = p := by
      unfold p
      rw [← map_star,star_eq_conjTranspose,conjTranspose_single,star_one]
    have he := ((stateCentralizer_iff N ξ p).mp (hp i)).2 (star a * y)
      (N.mul_mem (N.toStarSubalgebra.star_mem' ha) (hj _))
    have hh : Commute (star a) p := by simpa only [hstar] using (show Commute a p from hc i).star_star
    rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,← mul_assoc,
      ← hh.eq,mul_assoc,mul_assoc,hl,hr,mul_zero,ContinuousLinearMap.zero_apply,inner_zero_right,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at he
    exact he
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy =>
    have he : diagonal (diag (x+y)) = diagonal (diag x) + diagonal (diag y) :=
      (diagonal_add _ _).symm
    rw [he,map_add,map_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
      inner_add_right,inner_add_right,hx,hy]
  | h_std_basis i k t =>
    by_cases he : i = k
    · subst k
      have hfix : diagonal (diag (single i i t)) = single i i t := by
        ext a b
        by_cases hab : a = b
        · subst b; rw [diagonal_apply_eq,diag_apply]
        · rw [diagonal_apply_ne _ hab,single_apply]; split <;> grind
      rw [hfix]
    · have hz : diag (single i k t) = 0 := by
        funext a
        simp [single_apply]
        grind
      rw [hz,show diagonal (0 : I → ℂ) = 0 from diagonal_zero,map_zero,ContinuousLinearMap.zero_apply,inner_zero_right]
      have hs : single i k t = t • single i k (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [hs,map_smul,ContinuousLinearMap.smul_apply,inner_smul_right,h i k he,mul_zero]

include hj hp in
theorem diagonal_best (a : H →L[ℂ] H) (ha : a ∈ N)
    (hc : ∀ i, Commute a (j (single i i 1))) (X : Matrix I I ℂ) :
    ‖a ξ - j (diagonal (diag X)) ξ‖ ≤ ‖a ξ - j X ξ‖ := by
  let D := diagonal (diag X)
  have hd (i : I) : Commute (j D) (j (single i i 1)) := by
    change j D * j _ = j _ * j D
    rw [← map_mul,← map_mul]
    congr 1
    ext k l
    rw [diagonal_mul,mul_diagonal,single_apply]
    split
    · next he => rw [← he.1,← he.2,mul_one,one_mul]
    · simp
  have ho : ⟪a ξ - j D ξ,j D ξ - j X ξ⟫_ℂ = 0 := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,diagonal_inner j ξ N hj hp a ha hc X,
      diagonal_inner j ξ N hj hp _ (hj D) hd X]
    simp [D]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [sub_add_sub_cancel] at he
  change ‖a ξ - j D ξ‖ ≤ _
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖j D ξ - j X ξ‖]) (norm_nonneg _)

end
end Entropy
