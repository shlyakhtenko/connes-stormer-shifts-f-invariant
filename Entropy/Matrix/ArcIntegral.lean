import Entropy.Matrix.ArcCalculus

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S


variable {s : ℝ}
theorem arcKernelCont (n : ℕ) (hs' : s < 1) :
    ContinuousOn (Function.uncurry (arcKernel n)) (Icc (-s) s ×ˢ spectrum ℝ D) := by
  have ht : ∀ x ∈ Icc (-s) s ×ˢ spectrum ℝ D, |x.1| < 1 :=
    fun _ h => (abs_le.mpr h.1).trans_lt hs'
  have hn : ∀ x ∈ Icc (-s) s ×ˢ spectrum ℝ D, 1+x.1*x.2 ≠ 0 :=
    fun _ h => arcDen_ne S (ht _ h) _ h.2
  change ContinuousOn (fun p : ℝ × ℝ => arcKernel n p.1 p.2) _
  unfold arcKernel arcK arcF
  refine ContinuousOn.mul (ContinuousOn.div (ContinuousOn.mul
    (ContinuousOn.pow (ContinuousOn.div (by fun_prop) (by fun_prop) hn) n)
    (by fun_prop)) (by fun_prop) hn) (ContinuousOn.inv₀ (by fun_prop) ?_)
  exact fun _ h => (Real.sqrt_pos.mpr (arcSq_pos (ht _ h))).ne'

theorem arcIntegral (n : ℕ) (hs : 0 ≤ s) (hs' : s < 1) :
    ContinuousOn (arcMean n s) (spectrum ℝ D) ∧
    IntegrableOn (fun t => cfc (arcKernel n t) D) (Icc (-s) s) ∧
    cfc (arcMean n s) D = ∫ t in Icc (-s) s, cfc (arcKernel n t) D := by
  have hc := arcKernelCont S n hs'
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (spectrum.isCompact (𝕜 := ℝ) D)).exists_bound_of_continuousOn hc
  have hi : IntegrableOn (fun _ => B) (Icc (-s) s) volume := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hb : ∀ᵐ t ∂volume.restrict (Icc (-s) s), ∀ d ∈ spectrum ℝ D, ‖arcKernel n t d‖ ≤ B :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht d hd => hB (t,d) ⟨ht,hd⟩
  have he : arcMean n s = fun d => ∫ t in Icc (-s) s, arcKernel n t d := by
    ext d
    rw [arcMean, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  rw [he]
  refine ⟨?_, integrableOn_cfc measurableSet_Icc _ _ D hc hb hi.hasFiniteIntegral
    (offset_selfadjoint S), cfc_setIntegral measurableSet_Icc _ _ D hc hb hi.hasFiniteIntegral
    (offset_selfadjoint S)⟩
  refine continuousOn_of_dominated (F := fun d t => arcKernel n t d) ?_ ?_ hi ?_
  · intro d hd
    have ht : ContinuousOn (fun t => arcKernel n t d) (Icc (-s) s) :=
      hc.comp (show Continuous (fun t => (t,d)) by fun_prop).continuousOn
        (fun t ht => ⟨ht,hd⟩)
    exact ht.aestronglyMeasurable measurableSet_Icc
  · exact fun d hd => hb.mono fun t h => h d hd
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
      hc.comp (show Continuous (fun d => (t,d)) by fun_prop).continuousOn
        (fun d hd => ⟨ht,hd⟩)

end
end Entropy
