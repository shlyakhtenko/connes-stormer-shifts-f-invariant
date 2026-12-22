import Entropy.Matrix.Average
import Mathlib.Analysis.InnerProductSpace.StarOrder

namespace Entropy
open Matrix
open scoped CStarAlgebra InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {M : AlgebraData} {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype I] [DecidableEq I]
  (π : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : I → H)

attribute [local instance] matrixCStar

def compressMap : M →ₗ[ℂ] Matrix I I ℂ where
  toFun a := Matrix.of fun i j => ⟪v i,π a (v j)⟫_ℂ
  map_add' a b := by ext i j; simp
  map_smul' z a := by ext i j; simp

theorem compress_positive (n : ℕ) (X : CStarMatrix (Fin n) (Fin n) M.carrier)
    (hx : 0 ≤ X) : 0 ≤ X.map (compressMap π v) := by
  obtain ⟨Y,rfl⟩ := star_factor hx
  let w := fun k (p : Fin n × I) => π (Y k p.1) (v p.2)
  let D : Matrix (Fin n × I) (Fin n × I) ℂ := ∑ k, gram ℂ (w k)
  have hd : 0 ≤ D := Finset.sum_nonneg fun k _ => (posSemidef_gram ℂ (w k)).nonneg
  obtain ⟨L,hL⟩ := star_factor hd
  let B : CStarMatrix (Fin n) (Fin n) (fullMatrix I).carrier :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => Matrix.of fun a b => L (i,a) (j,b))
  suffices he : (star Y * Y).map (compressMap π v) = star B * B by
    rw [he]
    exact star_mul_self_nonneg _
  apply CStarMatrix.ext
  intro i j
  change compressMap π v ((star Y * Y) i j) = (star B * B) i j
  apply Matrix.ext
  intro a b
  trans D (i,a) (j,b)
  · rw [CStarMatrix.mul_apply,map_sum]
    simp only [D,Matrix.sum_apply,gram_apply,w]
    apply Finset.sum_congr rfl
    intro k _
    change ⟪v a,π (star (Y k i) * Y k j) (v b)⟫_ℂ = _
    rw [map_mul,map_star,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  · rw [hL,Matrix.mul_apply,Fintype.sum_prod_type,CStarMatrix.mul_apply]
    change _ = (∑ k, (star (B k i) * B k j : Matrix I I ℂ)) a b
    simp only [Matrix.sum_apply,Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply]
    rfl

def compressChannel (h : ∀ i j, ⟪v i,v j⟫_ℂ = if i = j then 1 else 0) :
    Channel M (fullMatrix I) where
  cp := { toLinearMap := compressMap π v, map_cstarMatrix_nonneg' := compress_positive π v }
  unital := by
    change compressMap π v 1 = (1 : Matrix I I ℂ)
    ext i j
    simp [compressMap,h,Matrix.one_apply]

variable (ι : Matrix I I ℂ →⋆ₐ[ℂ] M) (o : I) (ξ : H)

def columnVector (i : I) := π (ι (single i o 1)) ξ

theorem column_action (a b i : I) :
    π (ι (single a b 1)) (columnVector π ι o ξ i) =
      if b = i then columnVector π ι o ξ a else 0 := by
  unfold columnVector
  rw [← ContinuousLinearMap.mul_apply,← map_mul,← map_mul]
  by_cases h : b = i
  · subst i; rw [single_mul_single_same,one_mul,if_pos rfl]
  · rw [single_mul_single_of_ne (1 : ℂ) a b i h,map_zero,map_zero,if_neg h]; rfl

theorem column_orthonormal (hξ : ⟪ξ,π (ι (single o o 1)) ξ⟫_ℂ = 1) (i j : I) :
    ⟪columnVector π ι o ξ i,columnVector π ι o ξ j⟫_ℂ =
      if i = j then 1 else 0 := by
  unfold columnVector
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one,
    ← ContinuousLinearMap.mul_apply,← map_mul,← map_mul]
  by_cases h : i = j
  · subst j; rw [single_mul_single_same,one_mul,hξ,if_pos rfl]
  · rw [single_mul_single_of_ne (1 : ℂ) o i j h,map_zero,map_zero,if_neg h]
    simp

theorem column_retract (hξ : ⟪ξ,π (ι (single o o 1)) ξ⟫_ℂ = 1) :
    ∃ E : Channel M (fullMatrix I), (∀ a, E (ι a) = a) ∧
      ∀ a i j, (E a : Matrix I I ℂ) i j =
        ⟪columnVector π ι o ξ i,π a (columnVector π ι o ξ j)⟫_ℂ := by
  let v := columnVector π ι o ξ
  have hv := column_orthonormal π ι o ξ hξ
  refine ⟨compressChannel π v hv,?_,fun _ _ _ => rfl⟩
  intro a
  change compressMap π v (ι a) = a
  induction a using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => rw [map_add,map_add,hx,hy]
  | h_std_basis i j c =>
    have h : compressMap π v (ι (single i j 1)) = single i j 1 := by
      ext k l
      change ⟪v k,π (ι (single i j 1)) (v l)⟫_ℂ = _
      unfold v
      rw [column_action]
      by_cases hl : j = l
      · subst l
        rw [if_pos rfl,hv,Matrix.single_apply]
        simp [eq_comm]
      · rw [if_neg hl,inner_zero_right,Matrix.single_apply]
        simp [hl]
    simpa [Matrix.smul_single] using
      (show compressMap π v (ι (c • single i j 1)) = c • single i j 1 by
        rw [map_smul,map_smul,h])

end
end Entropy
