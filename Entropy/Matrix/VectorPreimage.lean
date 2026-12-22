import Entropy.Matrix.VectorClosed
import Entropy.Matrix.RelativeJoin

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem vector_preimage (N C : VonNeumannAlgebra K) (η : K)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hπ : ∀ a, π a ∈ stateCentralizer N η)
    (hφ : ∀ a, vecForm η (π a) = vecForm ξ a.val)
    (hd : oppositeCyclic N η) (hc : C ≤ stateCentralizer N η) :
    ∃ B : VonNeumannAlgebra H, B ≤ M ∧ ∀ a : M.toStarSubalgebra, a.val ∈ B ↔ π a ∈ C := by
  let D := C.toStarSubalgebra.comap π
  apply vector_closed_subalgebra M ξ D
  intro a ha
  change π a ∈ C
  apply central_approx_mem N η hd C hc (hπ a)
  intro ε hε
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := Metric.mem_closure_iff.mp ha (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨π b.val,b.property,?_⟩
  have h (z : M.toStarSubalgebra) : ‖π z η‖^2 = ‖z.val ξ‖^2 := by
    have he := hφ (star z*z)
    rw [map_mul,map_star] at he
    change ⟪η,(star (π z)*π z) η⟫_ℂ = ⟪ξ,(star z.val*z.val) ξ⟫_ℂ at he
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at he
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),he]
  rw [← map_sub,h]
  rw [dist_eq_norm] at hb
  exact (Real.lt_sqrt (norm_nonneg _)).mp hb

end
end Entropy
