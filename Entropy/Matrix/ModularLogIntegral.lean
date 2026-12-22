import Entropy.Matrix.RelativeInfimum
import Entropy.Matrix.ClassicalKernel
import Entropy.Matrix.ReferenceIntegral

namespace Entropy
open ClosedSubmodule MeasureTheory
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] vpGroup vpSpace

/-- Scalar evaluation of the negative logarithm via the resolvent. -/
theorem scalar_resolvent_log {a : ℝ} (ha : 0 < a) :
    (∫ s in Set.Ioo (0:ℝ) 1, ((1 + ((1-s)/s)*a)⁻¹ - s) / (s*(1-s))) = -Real.log a := by
  rw [← Real.log_inv,← log_gain_integral (inv_pos.mpr ha)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have h₀ := hs.1
  have h₁ := sub_pos.mpr hs.2
  have hp := reciprocal_pos (inv_pos.mpr ha) (show s ∈ Set.Icc (0:ℝ) 1 from ⟨h₀.le,hs.2.le⟩)
  unfold logBound
  have hh : 0 < 1 + ((1-s)/s)*a := by positivity
  rw [div_eq_div_iff (by positivity) hp.ne']
  field_simp
  ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)

/-- Resolvent integrand for the negative logarithm of the relative modular relation. -/
def modularLogKernel (s : ℝ) :=
  (⟪v,relativeResolvent B v ψ ((1-s)/s) v⟫_ℝ - s) / (s*(1-s))

/-- Finite relative entropy for a unit vector, used with an integrability proof. -/
def modularLogIntegral := ∫ s in Set.Ioo (0:ℝ) 1, modularLogKernel B v ψ s

theorem modular_log_kernel_eq (hv : ‖v‖ = 1)
    (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (hω : ∀ x : B.toStarSubalgebra, ω x.val = ψ x)
    (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    modularLogKernel B v ψ s = relativeKernel v B ω s := by
  rw [relativeKernel,relative_inf_resolvent B v ψ ω hω (div_pos (sub_pos.mpr hs.2) hs.1),
    hv,modularLogKernel]
  ring

theorem modular_log_integral_eq (hv : ‖v‖ = 1)
    (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (hω : ∀ x : B.toStarSubalgebra, ω x.val = ψ x)
    (hi : IntegrableOn (relativeKernel v B ω) (Set.Ioo (0:ℝ) 1)) :
    IntegrableOn (modularLogKernel B v ψ) (Set.Ioo (0:ℝ) 1) ∧
    modularLogIntegral B v ψ = relativeIntegral v B ω := by
  have he : modularLogKernel B v ψ =ᵐ[volume.restrict (Set.Ioo 0 1)] relativeKernel v B ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact modular_log_kernel_eq B v ψ hv ω hω s hs
  exact ⟨hi.congr he.symm,integral_congr_ae he⟩

end
end Entropy
