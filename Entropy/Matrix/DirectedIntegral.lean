import Entropy.Matrix.RationalTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

open Filter MeasureTheory Set Topology
variable (v : H) (D : Set (VonNeumannAlgebra H)) (hn : D.Nonempty) (hd : DirectedOn (· ≤ ·) D)

variable [Nonempty I] (hv : ‖v‖ = 1)

include hn hd hv in
theorem directed_divergence :
    IsLUB (siteDivergence f v '' D) (siteDivergence f v (sSup D)) := by
  constructor
  · rintro _ ⟨B,hb,rfl⟩
    exact site_divergence_mono f v B hv (le_sSup hb)
  intro c hc
  obtain ⟨F,hF,ht⟩ := sample_inf f v D hn hd
  have hlim : Tendsto (fun S => siteDivergence f v (F S)) atTop
      (𝓝 (siteDivergence f v (sSup D))) := by
    have hdim : 1 ≤ (Fintype.card I : ℝ)^2 := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun S => siteKernel f v (F S)) (f := siteKernel f v (sSup D))
      (μ := volume.restrict (Ioo (0:ℝ) 1)) (logBound (Fintype.card I ^ 2 : ℝ))
      (Eventually.of_forall fun S => (kernel_measurable f v (F S)).aestronglyMeasurable)
      (Eventually.of_forall fun S => ?_)
      ((log_bound_integrable hdim).mono_set Ioo_subset_Icc_self) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      obtain ⟨hp,hu⟩ := kernel_bounds f v (F S) hv s hs
      rwa [Real.norm_eq_abs,abs_of_nonneg hp]
    · exact Eventually.of_forall fun s =>
        (tendsto_const_nhds.sub (ht _ (le_max_right ((1-s)/s) 0))).div_const _
  exact le_of_tendsto hlim (Eventually.of_forall fun S => hc ⟨_,hF S,rfl⟩)

include hn hd hv in
theorem directed_conditional (A : VonNeumannAlgebra H) :
    IsGLB (traceConditional f v A '' D) (traceConditional f v A (sSup D)) := by
  let E := (fun B => A ⊔ B) '' D
  have he : E.Nonempty := hn.image _
  have hdir : DirectedOn (· ≤ ·) E := by
    rintro _ ⟨B,hb,rfl⟩ _ ⟨C,hc,rfl⟩
    obtain ⟨L,hl,h₁,h₂⟩ := hd B hb C hc
    exact ⟨_,⟨L,hl,rfl⟩,sup_le_sup le_rfl h₁,sup_le_sup le_rfl h₂⟩
  have hs : sSup E = A ⊔ sSup D := by
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨B,hb,rfl⟩
      exact sup_le_sup le_rfl (le_sSup hb)
    · obtain ⟨B,hb⟩ := hn
      apply sup_le
      · exact le_sup_left.trans (le_sSup (show A ⊔ B ∈ E from ⟨B,hb,rfl⟩))
      · exact sSup_le fun C hc => le_sup_right.trans
          (le_sSup (show A ⊔ C ∈ E from ⟨C,hc,rfl⟩))
  constructor
  · rintro _ ⟨B,hb,rfl⟩
    exact trace_conditional_anti f v hv A (le_sSup hb)
  · intro c hc
    unfold traceConditional
    rw [← hs,le_sub_comm]
    apply (directed_divergence f v E he hdir hv).2
    rintro _ ⟨_,⟨B,hb,rfl⟩,rfl⟩
    exact le_sub_comm.mp (hc ⟨B,hb,rfl⟩)

end
end Entropy
