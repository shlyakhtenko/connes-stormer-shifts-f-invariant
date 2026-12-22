import Mathlib.Topology.Algebra.LinearMapCompletion
import Entropy.Matrix.KernelSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace Entropy
open UniformSpace Finset
open scoped InnerProductSpace
noncomputable section
variable {X : Type} (K : PositiveKernel X) (g h : X → X)

def kernelLinear : kernelPre K →ₗ[ℂ] kernelPre K :=
  (Finsupp.linearCombination ℂ (fun i => kernelBasis K (g i))).comp (kernelCoords K).toLinearMap

theorem kernel_linear_basis (i : X) :
    kernelLinear K g (kernelBasis K i) = kernelBasis K (g i) := by
  simp [kernelLinear,kernelBasis]

theorem kernel_linear_inner (a b : kernelPre K) :
    ⟪kernelLinear K g a,kernelLinear K g b⟫_ℂ =
      (kernelCoords K a).sum fun i z => (kernelCoords K b).sum fun j w =>
        star z * w * K.coeff (g i) (g j) := by
  simp only [kernelLinear,LinearMap.comp_apply,LinearEquiv.coe_coe,
    Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,kernel_basis_inner,Complex.star_def,mul_assoc,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

variable (c : ℝ) (hc : 0 ≤ c)
    (he : ∀ x y, K.coeff (g x) (g y) + K.coeff (h x) (h y) = (c : ℂ)^2 * K.coeff x y)

include he hc in
theorem kernel_linear_bound (a : kernelPre K) : ‖kernelLinear K g a‖ ≤ c * ‖a‖ := by
  have hv :
      ⟪kernelLinear K g a,kernelLinear K g a⟫_ℂ + ⟪kernelLinear K h a,kernelLinear K h a⟫_ℂ =
        (c : ℂ)^2 * ⟪a,a⟫_ℂ := by
    rw [kernel_linear_inner,kernel_linear_inner]
    change _ = (c : ℂ)^2 * ((kernelCoords K a).sum fun i z =>
      (kernelCoords K a).sum fun j w => star z * w * K.coeff i j)
    simp only [Finsupp.sum,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← mul_add,he]
    ring
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,← Complex.ofReal_add,
    ← Complex.ofReal_mul,Complex.ofReal_inj] at hv
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)),mul_pow]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hv.le

def kernelOperator (hc : 0 ≤ c)
    (he : ∀ x y, K.coeff (g x) (g y) + K.coeff (h x) (h y) = (c : ℂ)^2 * K.coeff x y) :
    kernelHilbert K →L[ℂ] kernelHilbert K :=
  ((kernelLinear K g).mkContinuous c (kernel_linear_bound K g h c hc he)).completion

include he hc in
theorem kernel_operator_point (i : X) :
    kernelOperator K g h c hc he (kernelPoint K i) = kernelPoint K (g i) := by
  change kernelOperator K g h c hc he ((kernelBasis K i : kernelPre K) : kernelHilbert K) = _
  simp only [kernelOperator,ContinuousLinearMap.completion_apply_coe,LinearMap.mkContinuous_apply,
    kernel_linear_basis]
  rfl

end
end Entropy
