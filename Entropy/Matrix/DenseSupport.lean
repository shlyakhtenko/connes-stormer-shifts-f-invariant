import Entropy.Matrix.PolarFixed
import Entropy.Matrix.RealCommute
import Entropy.Matrix.SignApproximation
import Entropy.Matrix.LeastVector

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

theorem dense_support (K : ClosedSubmodule ℝ H) (D C : Set H) (hd : (K : Set H) = closure D)
    (hsub : C ⊆ K) (hne : C.Nonempty) (hc : Convex ℝ C) (L : ℝ)
    (hb : ∀ x ∈ C, ‖x‖ ≤ L) (u : H) (hu : u ∈ K)
    (hs : ∀ y ∈ D, ∃ x ∈ C, ⟪u,y⟫_ℝ ≤ ⟪x,y⟫_ℝ) : u ∈ closure C := by
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex hne.closure
    isClosed_closure.isComplete hc.closure u
  have hp := (norm_eq_iInf_iff_real_inner_le_zero hc.closure hv).mp he
  let z := u - v
  have hz : z ∈ closure D := by
    rw [← hd]
    exact K.toSubmodule.sub_mem hu (closure_minimal hsub K.isClosed hv)
  have h : ⟪z,z⟫_ℝ ≤ (L + ‖v‖) * ‖z-z‖ := by
    refine closure_minimal (s := D) (t := {y | ⟪z,y⟫_ℝ ≤ (L + ‖v‖) * ‖y-z‖})
      ?_ (isClosed_le (by fun_prop) (by fun_prop)) hz
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hs y hy
    have hxz : ⟪x-v,z⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact hp x (subset_closure hx)
    have hn : ⟪x-v,y-z⟫_ℝ ≤ (L + ‖v‖) * ‖y-z‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le x v).trans (add_le_add_left (hb x hx) _)) (norm_nonneg _))
    rw [inner_sub_right] at hn
    change ⟪u-v,y⟫_ℝ ≤ _
    rw [inner_sub_left]
    rw [inner_sub_left] at hn
    linarith
  rw [sub_self,norm_zero,mul_zero] at h
  have heq := sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
    (le_antisymm h real_inner_self_nonneg))
  exact heq.symm ▸ hv

end
end Entropy
