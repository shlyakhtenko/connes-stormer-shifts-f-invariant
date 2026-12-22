import Entropy.Matrix.Output
import Entropy.Matrix.DirectSum
import Entropy.Matrix.ProductGNS

namespace Entropy
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I] (f : Matrix I I ℂ →ₗ[ℂ] ℂ)

def stateMatrix : Matrix I I ℂ := Matrix.of fun i j => f (single j i 1)

theorem state_matrix_trace (X : Matrix I I ℂ) :
    f X = (stateMatrix f * X).trace := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => rw [map_add,mul_add,trace_add,hX,hY]
  | h_std_basis i j z =>
    have he : f (single i j z) = z • f (single i j 1) := by
      simpa [Matrix.smul_single] using map_smul f z (single i j 1)
    rw [he,trace_mul_single,smul_eq_mul,mul_comm]
    rfl

theorem state_matrix_posdef (hs : ∀ X, f (star X) = star (f X))
    (hf : ∀ X, 0 < X → 0 < f X) : (stateMatrix f).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [conjTranspose_apply,stateMatrix,of_apply,← hs,star_eq_conjTranspose]
    simp
  · intro x hx
    have h := state_matrix_trace f (vecMulVec x (star x))
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at h
    rw [← h]
    apply hf
    refine lt_of_le_of_ne (posSemidef_vecMulVec_self_star x).nonneg ?_
    intro he
    apply hx
    funext i
    have hi := congrArg (fun M : Matrix I I ℂ => M i i) he.symm
    simpa [vecMulVec] using hi

theorem positive_functional_star {M : AlgebraData} (φ : M →ₚ[ℂ] ℂ) (x : M) :
    φ (star x) = star (φ x) := by
  have h := inner_conj_symm (𝕜 := ℂ) (φ.gnsStarAlgHom x (cyclicVector φ))
    (φ.gnsStarAlgHom 1 (cyclicVector φ))
  simpa only [cyclic_pair,star_one,one_mul,mul_one,Complex.star_def] using h.symm

theorem normalized_state_matrix [Nonempty I] (hs : ∀ X, f (star X) = star (f X))
    (hf : ∀ X, 0 < X → 0 < f X) :
    ∃ (p : ℝ) (D : Density I), 0 < p ∧ D.matrix.PosDef ∧
      ∀ X, f X = (p : ℂ) * (D.matrix * X).trace := by
  have hd := state_matrix_posdef f hs hf
  let p := (stateMatrix f).trace.re
  have hp : 0 < p := (Complex.pos_iff.mp hd.trace_pos).1
  have he : (stateMatrix f).trace = (p : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.pos_iff.mp hd.trace_pos).2.symm
  have hpc : (0 : ℂ) < (p : ℂ) := by exact_mod_cast hp
  have hpd := hd.smul (show (0 : ℂ) < (p : ℂ)⁻¹ by
    rw [← Complex.ofReal_inv]; exact_mod_cast inv_pos.mpr hp)
  have hn : ((p : ℂ)⁻¹ • stateMatrix f).trace = 1 := by
    rw [trace_smul,he,smul_eq_mul,inv_mul_cancel₀ hpc.ne']
  refine ⟨p,⟨_,hpd.posSemidef,hn⟩,hp,hpd,fun X => ?_⟩
  change f X = (p : ℂ) * (((p : ℂ)⁻¹ • stateMatrix f) * X).trace
  rw [state_matrix_trace,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_inv_cancel_left₀ hpc.ne']

end
end Entropy
