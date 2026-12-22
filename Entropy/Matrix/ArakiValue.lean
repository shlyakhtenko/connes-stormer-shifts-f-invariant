import Entropy.Matrix.SpectralLogLimit
import Entropy.Matrix.ModularProduct
import Entropy.Matrix.FactorEntropy

namespace Entropy
open Set MeasureTheory ClosedSubmodule Filter
open scoped InnerProductSpace ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] vpGroup vpSpace

/-- With u = (1+λ)⁻¹ this is log ((n+1+λ)/(1+(n+1)λ)). -/
def regularizedLog (n : ℕ) (u : ℝ) :=
  Real.log (1 + (n:ℝ)*u) - Real.log (1 + (n:ℝ)*(1-u))

theorem log_window_regularization (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    logWindow (logCut n) (1-logCut n) u = regularizedLog n u := by
  have h₀ := hu.1
  have h₁ := sub_nonneg.mpr hu.2
  have h (x : ℝ) : spectralBlend (1-logCut n) x =
      (1+(n:ℝ)*x) / ((n:ℝ)+2) := by
    unfold spectralBlend logCut
    field_simp
    ring
  have k : spectralBlend (logCut n) u = spectralBlend (1-logCut n) (1-u) := by
    unfold spectralBlend
    ring
  rw [logWindow,k,h,h,Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),regularizedLog]
  ring

theorem regularized_log_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => regularizedLog n (1+r)⁻¹) atTop (𝓝 (-Real.log r)) := by
  let u := (1+r)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < 1-u := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hc : Tendsto logCut atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun n => logWindow (logCut n) (1-logCut n) u) atTop
      (𝓝 (Real.log u - Real.log (1-u))) := by
    have h : ContinuousAt (fun s => logWindow s (1-s) u) 0 := by
      unfold logWindow spectralBlend
      apply ContinuousAt.sub
      · apply ContinuousAt.log (by fun_prop)
        simpa using hu.ne'
      · apply ContinuousAt.log (by fun_prop)
        simpa using hv.ne'
    simpa [logWindow,spectralBlend] using h.tendsto.comp hc
  have hru : 1-u = r*u := by unfold u; field_simp; ring
  have hl : Real.log u - Real.log (1-u) = -Real.log r := by
    rw [hru,Real.log_mul hr.ne' hu.ne']
    ring
  rw [hl] at he
  exact he.congr (fun n => log_window_regularization n ⟨hu.le,by linarith⟩)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)

/-- The finite Araki value via bounded logarithms of U = (1 + Δ)⁻¹. -/
def HasArakiValue (d : ℝ) : Prop :=
  Tendsto (fun n => ⟪v,cfc (regularizedLog n) (modularContraction B v ψ) v⟫_ℝ)
    atTop (𝓝 d)

theorem araki_value_iff (hv : ‖v‖ = 1)
    (hi : IntegrableOn (modularLogKernel B v ψ) (Ioo (0:ℝ) 1)) (d : ℝ) :
    HasArakiValue B v ψ d ↔ d = modularLogIntegral B v ψ := by
  obtain ⟨hu,hb⟩ := modular_contraction_bounds B v ψ
  have h : HasArakiValue B v ψ (modularLogIntegral B v ψ) := by
    refine (spectral_log_limit B v ψ hv hi).congr ?_
    intro n
    have he : modularLogApprox B v ψ n = cfc (regularizedLog n) (modularContraction B v ψ) :=
      cfc_congr (fun _ hx => log_window_regularization n (positive_contraction_spectrum _ hu hb hx))
    rw [he]
  exact ⟨fun hd => tendsto_nhds_unique hd h,fun e => e.symm ▸ h⟩

end
end Entropy
