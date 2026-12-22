import Entropy.Matrix.RelativeRotation
import Entropy.Matrix.RelativeTomita

namespace Entropy
open WithLp ClosedSubmodule Complex
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)


def modularContraction : H →L[ℂ] H where
  toFun := graphContraction (relativeTomitaGraph B v ψ)
  map_add' := map_add _
  map_smul' c x := by
    have h (y : H) : c • y = c.re • y + c.im • (I • y) := by
      rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,re_add_im]
    rw [h,map_add,map_smul,map_smul,relative_contraction_I]
    exact (h _).symm
  cont := by fun_prop

theorem modular_contraction_symmetric (x y : H) :
    ⟪modularContraction B v ψ x,y⟫_ℂ = ⟪x,modularContraction B v ψ y⟫_ℂ := by
  have h (z : H) : (⟪modularContraction B v ψ z,y⟫_ℂ).re =
      (⟪z,modularContraction B v ψ y⟫_ℂ).re :=
    graph_contraction_symm (relativeTomitaGraph B v ψ) z y
  apply Complex.ext (h x)
  simpa [inner_smul_left] using h (I • x)

theorem modular_contraction_bounds :
    0 ≤ modularContraction B v ψ ∧ modularContraction B v ψ ≤ 1 := by
  constructor
  · rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact ⟨modular_contraction_symmetric B v ψ,
      fun x => (graph_contraction_bounds (relativeTomitaGraph B v ψ) x).1⟩
  rw [← sub_nonneg,ContinuousLinearMap.nonneg_iff_isPositive]
  constructor
  · intro x y
    change ⟪x - modularContraction B v ψ x,y⟫_ℂ = ⟪x,y - modularContraction B v ψ y⟫_ℂ
    rw [inner_sub_left,inner_sub_right,modular_contraction_symmetric]
  intro x
  change 0 ≤ ⟪x - modularContraction B v ψ x,x⟫_ℝ
  rw [inner_sub_left,real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (graph_contraction_bounds (relativeTomitaGraph B v ψ) x).2

end
end Entropy
