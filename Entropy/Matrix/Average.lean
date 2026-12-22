import Entropy.Matrix.ClassicalBound

namespace Entropy
open Matrix
open scoped CStarAlgebra InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (s : ModularModel M H) {I : Type} [Fintype I] [DecidableEq I]

def vectorEval (v : H) : M →ₗ[ℂ] ℂ where
  toFun x := ⟪v,s.act x v⟫_ℂ
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem vector_matrix_nonneg (v : H) (n : ℕ)
    (X : CStarMatrix (Fin n) (Fin n) M.carrier) (hx : 0 ≤ X) :
    0 ≤ Matrix.of (fun i j => vectorEval s v (X i j)) := by
  obtain ⟨Y,rfl⟩ := star_factor hx
  let w := fun k i => s.act (Y k i) v
  suffices he : Matrix.of (fun i j => vectorEval s v ((star Y * Y) i j)) =
      ∑ k, gram ℂ (w k) by
    rw [he]
    exact Finset.sum_nonneg fun k _ => (posSemidef_gram ℂ (w k)).nonneg
  ext i j
  simp only [Matrix.sum_apply,of_apply,CStarMatrix.mul_apply,CStarMatrix.star_apply,
    map_sum,gram_apply]
  apply Finset.sum_congr rfl
  intro k _
  change ⟪v,s.act (star (Y k i) * Y k j) v⟫_ℂ = _
  rw [s.mul,s.adjoint]

attribute [local instance] dsCStar dsPiCStar dsOrder

def vectorList (v : I → H) : M →ₗ[ℂ] (sumAlgebra (fun _ : I => Unit)).carrier where
  toFun x i := Matrix.of fun _ _ => vectorEval s (v i) x
  map_add' := by intros; funext i; ext; simp
  map_smul' := by intros; funext i; ext; simp

omit [DecidableEq I] in
theorem vectorList_positive (v : I → H) (n : ℕ)
    (X : CStarMatrix (Fin n) (Fin n) M.carrier) (hx : 0 ≤ X) :
    0 ≤ X.map (vectorList s v) := by
  choose B hB using fun i => star_factor (vector_matrix_nonneg s (v i) n X hx)
  let N : CStarMatrix (Fin n) (Fin n) (sumAlgebra (fun _ : I => Unit)).carrier :=
    CStarMatrix.ofMatrix (Matrix.of fun i j a => Matrix.of fun _ _ => B a i j)
  suffices he : X.map (vectorList s v) = star N * N by
    rw [he]
    exact star_mul_self_nonneg _
  apply CStarMatrix.ext
  intro i j
  funext a
  ext x y
  change (Matrix.of (fun i j => vectorEval s (v a) (X i j))) i j = _
  rw [hB a,CStarMatrix.mul_apply,Matrix.mul_apply]
  simp only [CStarMatrix.star_apply,Finset.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  change star (B a) i k * B a k j = (star (N k i a) * N k j a) x y
  rw [Matrix.mul_apply,Fintype.sum_unique]
  rfl

def vectorChannel (v : I → H) (hv : ∀ i, ⟪v i,v i⟫_ℂ = 1) :
    Channel M (sumAlgebra (fun _ : I => Unit)) where
  cp := { toLinearMap := vectorList s v, map_cstarMatrix_nonneg' := vectorList_positive s v }
  unital := by
    funext i
    ext x y
    change ⟪v i,s.act 1 (v i)⟫_ℂ = (1 : Matrix Unit Unit ℂ) x y
    rw [s.one,hv,Matrix.one_apply,if_pos (Subsingleton.elim x y)]

open scoped Classical

def unitOrState (v : H) := if v = 0 then s.ξ else (‖v‖ : ℂ)⁻¹ • v

theorem unitOrState_norm (v : H) :
    ⟪unitOrState s v,unitOrState s v⟫_ℂ = 1 := by
  unfold unitOrState
  split
  · exact s.norm
  · next h =>
      rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K]
      have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      simp only [RCLike.ofReal_eq_complex_ofReal,map_inv₀,Complex.conj_ofReal]
      field_simp

theorem unitOrState_weight (v : H) (x : M) :
    ⟪v,v⟫_ℂ * vectorEval s (unitOrState s v) x = ⟪v,s.act x v⟫_ℂ := by
  by_cases h : v = 0
  · simp [h]
  change ⟪v,v⟫_ℂ * ⟪unitOrState s v,s.act x (unitOrState s v)⟫_ℂ = _
  rw [unitOrState,if_neg h,map_smul,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K]
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  simp only [RCLike.ofReal_eq_complex_ofReal,map_inv₀,Complex.conj_ofReal]
  field_simp

def averageChannel (a : LabelPartition I M) :=
  vectorChannel s (fun i => unitOrState s (s.act (a.atom i) s.ξ))
    (fun _ => unitOrState_norm s _)

end
end Entropy
