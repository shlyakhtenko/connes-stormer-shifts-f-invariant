import Entropy.Matrix.Product
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

namespace Entropy
open Matrix Finset Real Filter Topology Unitary
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

theorem density_spectrum (ρ : Density ι) : spectrum ℝ ρ.matrix ⊆ Set.Icc 0 1 := by
  rw [ρ.positive.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  exact ⟨weights_nonneg ρ i, (single_le_sum (f := weights ρ)
    (fun j _ => weights_nonneg ρ j) (mem_univ i)).trans (weights_sum ρ).le⟩

theorem entropy_trace (ρ : Density ι) :
    vonEntropy ρ = (cfc negMulLog ρ.matrix).trace.re := by
  rw [ρ.positive.isHermitian.cfc_eq,IsHermitian.cfc,conjStarAlgAut_apply,trace_mul_cycle]
  simp [vonEntropy,spectralSum,weights,trace_diagonal,Complex.re_sum]

variable {I : Type*} {l : Filter I}

set_option maxHeartbeats 700000 in
theorem entropy_tendsto {ρ : I → Density ι} {σ : Density ι}
    (h : ∀ i j, Tendsto (fun k => (ρ k).matrix i j) l (𝓝 (σ.matrix i j))) :
    Tendsto (fun k => vonEntropy (ρ k)) l (𝓝 (vonEntropy σ)) := by
  have hm : Tendsto (fun k => (ρ k).matrix) l (𝓝 σ.matrix) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  letI : CStarAlgebra (Matrix ι ι ℂ) := {}
  have hc : ContinuousOn (cfc negMulLog : Matrix ι ι ℂ → Matrix ι ι ℂ)
      {a | IsSelfAdjoint a ∧ spectrum ℝ a ⊆ Set.Icc 0 1} :=
    continuousOn_cfc (Matrix ι ι ℂ) isCompact_Icc negMulLog continuous_negMulLog.continuousOn
  have ht := (hc σ.matrix ⟨σ.positive.isHermitian.isSelfAdjoint,density_spectrum σ⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hm (Eventually.of_forall
      fun k => ⟨(ρ k).positive.isHermitian.isSelfAdjoint,density_spectrum (ρ k)⟩))
  simp only [entropy_trace]
  exact (Complex.continuous_re.comp
    (continuous_id (X := Matrix ι ι ℂ)).matrix_trace).continuousAt.tendsto.comp ht

variable [Fintype κ] [DecidableEq κ]

def conditionalEntropy (ρ : Density (ι × κ)) := vonEntropy ρ - vonEntropy (marginalB ρ)

theorem conditional_tendsto {ρ : I → Density (ι × κ)} {σ : Density (ι × κ)}
    (h : ∀ i j, Tendsto (fun k => (ρ k).matrix i j) l (𝓝 (σ.matrix i j))) :
    Tendsto (fun k => conditionalEntropy (ρ k)) l (𝓝 (conditionalEntropy σ)) := by
  apply (entropy_tendsto h).sub
  apply entropy_tendsto
  intro i j
  simp only [marginalB_entry]
  exact tendsto_finsetSum _ fun a _ => h (a,i) (a,j)

end
end Entropy
