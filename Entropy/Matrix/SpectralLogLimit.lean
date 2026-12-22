import Entropy.Matrix.SpectralLogKernel
import Entropy.Matrix.SpectralLogWindow

namespace Entropy
open Set MeasureTheory ClosedSubmodule Filter
open scoped InnerProductSpace ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] vpGroup vpSpace

def logCut (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)

theorem log_cut_bounds (n : ℕ) :
    0 < logCut n ∧ 1-logCut n < 1 ∧ logCut n ≤ 1-logCut n := by
  have h : 0 < logCut n := by unfold logCut; positivity
  have h' : logCut n ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨h,by linarith,by linarith⟩

theorem log_cut_exhaustion :
    Monotone (fun n => Icc (logCut n) (1-logCut n)) ∧
    (⋃ n, Icc (logCut n) (1-logCut n)) = Ioo 0 1 := by
  constructor
  · intro m n h
    have hm : logCut n ≤ logCut m := one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) _)
    exact Icc_subset_Icc hm (sub_le_sub_left hm _)
  apply Set.Subset.antisymm
  · exact iUnion_subset fun n => Icc_subset_Ioo (log_cut_bounds n).1 (log_cut_bounds n).2.1
  intro s hs
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/s) (1/(1-s)))
  have hh : 0 < 1-s := sub_pos.mpr hs.2
  apply mem_iUnion.mpr
  have h₀ : logCut n ≤ s := by
    unfold logCut
    rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ hs.1]
    linarith [(max_lt_iff.mp hn).1]
  have h₁ : logCut n ≤ 1-s := by
    unfold logCut
    rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ hh]
    linarith [(max_lt_iff.mp hn).2]
  exact ⟨n,h₀,by linarith⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)

/-- A bounded spectral approximation to the negative relative modular logarithm. -/
def modularLogApprox (n : ℕ) : H →L[ℂ] H :=
  cfc (logWindow (logCut n) (1-logCut n)) (modularContraction B v ψ)

theorem modular_log_approx_eq (hv : ‖v‖ = 1) (n : ℕ) :
    ⟪v,modularLogApprox B v ψ n v⟫_ℝ =
      ∫ s in Icc (logCut n) (1-logCut n), modularLogKernel B v ψ s := by
  let U := modularContraction B v ψ
  let L : (H →L[ℂ] H) →L[ℝ] ℝ :=
    (innerSL ℝ v).comp ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ)
  obtain ⟨hu,hb⟩ := modular_contraction_bounds B v ψ
  obtain ⟨ha,hb',hab⟩ := log_cut_bounds n
  obtain ⟨hi,he⟩ := spectral_log_window U hu hb ha hb' hab
  change L (cfc (logWindow (logCut n) (1-logCut n)) U) = _
  rw [← he,← L.integral_comp_comm hi]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  exact (spectral_kernel_eq B v ψ hv (Icc_subset_Ioo ha hb' hs)).symm

theorem spectral_log_limit (hv : ‖v‖ = 1)
    (hi : IntegrableOn (modularLogKernel B v ψ) (Ioo (0:ℝ) 1)) :
    Tendsto (fun n => ⟪v,modularLogApprox B v ψ n v⟫_ℝ) atTop (𝓝 (modularLogIntegral B v ψ)) := by
  obtain ⟨hm,he⟩ := log_cut_exhaustion
  rw [← he] at hi
  have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hm hi
  rw [he] at h
  simpa only [modular_log_approx_eq B v ψ hv,modularLogIntegral] using h

end
end Entropy
