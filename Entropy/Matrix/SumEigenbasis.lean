import Entropy.Matrix.Diagonal
import Entropy.Matrix.SumSites
import Entropy.Matrix.IndependentSites

namespace Entropy
set_option maxHeartbeats 650000
open Matrix Finset Unitary Real
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem eigen_state (D : Density I) (X : Matrix I I ℂ) :
    (D.matrix * X).trace = ∑ i, (weights D i : ℂ) *
      (conjStarAlgAut ℂ _ (eigenRotation D) X) i i := by
  let u := eigenRotation D
  have h := trace_rotate D u (conjStarAlgAut ℂ _ u X)
  have he : star u.val * (conjStarAlgAut ℂ _ u X) * u.val = X := by
    rw [conjStarAlgAut_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Unitary.coe_star_mul_self,one_mul,Matrix.mul_assoc,Unitary.coe_star_mul_self,mul_one]
  rw [he] at h
  have hd : (rotate D u).matrix = diagonal (fun i => (weights D i : ℂ)) := by
    unfold rotate u eigenRotation
    simp only [IsHermitian.conjStarAlgAut_star_eigenvectorUnitary]
    rfl
  rw [← h,hd,Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,diagonal_mul]

variable {α : Type} [Fintype α] [DecidableEq α]
  (d : α → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
  (p : α → ℝ) (D : ∀ a, Density (d a))

def sumWeights (x : Σ a, d a) := p x.1 * weights (D x.1) x.2

omit [DecidableEq α] in
theorem sum_weights_total (h : ∑ a, p a = 1) :
    ∑ i, sumWeights d p D i = 1 := by
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro a _
  simp only [sumWeights,← mul_sum]
  rw [weights_sum (D a),mul_one]

omit [DecidableEq α] in
theorem sum_weights_entropy :
    spectralSum (sumWeights d p D) =
      spectralSum p + ∑ a, p a * vonEntropy (D a) := by
  unfold spectralSum vonEntropy
  rw [Fintype.sum_sigma,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [sumWeights,negMulLog_mul,sum_add_distrib,
    ← mul_sum,← sum_mul,spectralSum]
  rw [weights_sum (D a),one_mul]

def sumCoordinateEquiv (e : ∀ a, Matrix (d a) (d a) ℂ ≃⋆ₐ[ℂ] Matrix (d a) (d a) ℂ) :
    (sumAlgebra d).carrier ≃⋆ₐ[ℂ] (sumAlgebra d).carrier where
  toFun X a := e a (X a)
  invFun X a := (e a).symm (X a)
  left_inv X := funext fun a => (e a).symm_apply_apply (X a)
  right_inv X := funext fun a => (e a).apply_symm_apply (X a)
  map_mul' X Y := funext fun a => map_mul (e a) (X a) (Y a)
  map_add' X Y := funext fun a => map_add (e a) (X a) (Y a)
  map_smul' c X := funext fun a => map_smul (e a) c (X a)
  map_star' X := funext fun a => map_star (e a) (X a)

def sumEigenEquiv := sumCoordinateEquiv d (fun a => conjStarAlgAut ℂ _ (eigenRotation (D a)))

def sumState (X : sumAlgebra d) :=
  ∑ a, (p a : ℂ) * ((D a).matrix * X a).trace

theorem sum_state_coordinates (X : sumAlgebra d) :
    (∑ i, (sumWeights d p D i : ℂ) * (blockEmbed d (sumEigenEquiv d D X)) i i) =
      sumState d p D X := by
  rw [Fintype.sum_sigma,sumState]
  apply sum_congr rfl
  intro a _
  rw [eigen_state,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [sumWeights,Complex.ofReal_mul,mul_assoc]
  change _ * (_ * blockDiagonal' (sumEigenEquiv d D X) ⟨a,i⟩ ⟨a,i⟩) = _
  rw [blockDiagonal'_apply_eq]
  rfl

end
end Entropy
