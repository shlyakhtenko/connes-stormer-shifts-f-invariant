import Entropy.Matrix.SpectralPencil
import Entropy.Matrix.ModularLogIntegral

namespace Entropy
open Set MeasureTheory ClosedSubmodule
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)

theorem spectral_kernel_eq (hv : ‖v‖ = 1) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    modularLogKernel B v ψ s = ⟪v,cfc (spectralSlope s) (modularContraction B v ψ) v⟫_ℝ := by
  let U := modularContraction B v ψ
  let G := relativeTomitaGraph B v ψ
  let t := (1-s)/s
  have ht : 0 < t := div_pos (sub_pos.mpr hs.2) hs.1
  obtain ⟨hu,hb⟩ := modular_contraction_bounds B v ψ
  obtain ⟨W,hw,he⟩ := contraction_pencil U hu hb hs
  have hp : graphContraction G (W v) + t • (W v - graphContraction G (W v)) = v := by
    have h := DFunLike.congr_fun hw v
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply] at h
    exact h
  have hf : relativeResolvent B v ψ t v = s • v + (s*(1-s)) • cfc (spectralSlope s) U v := by
    have h := DFunLike.congr_fun he v
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply] at h
    exact (graph_resolvent_from_contraction G ht v (W v) hp).trans h
  unfold modularLogKernel
  rw [hf,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
  have h₀ := hs.1
  have h₁ := sub_pos.mpr hs.2
  rw [div_eq_iff (by positivity)]
  unfold U
  ring

end
end Entropy
