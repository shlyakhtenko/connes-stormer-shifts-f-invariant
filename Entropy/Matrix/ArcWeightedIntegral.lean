import Entropy.Matrix.ArcPhaseTest

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 650000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S


variable {s : ℝ}
variable (r : ℝ) (L : ℂ →L[ℝ] ℝ)
def weightedKernel (n : ℕ) (t d : ℝ) := L (arcPhase r t) * arcKernel n t d

theorem weightedKernel_cont (n : ℕ) (hs' : s < 1) :
    ContinuousOn (Function.uncurry (weightedKernel r L n)) (Icc (-s) s ×ˢ spectrum ℝ D) := by
  change ContinuousOn (fun p : ℝ × ℝ => L (arcPhase r p.1) * arcKernel n p.1 p.2) _
  refine ContinuousOn.mul ?_ (arcKernelCont S n hs')
  intro p hp
  have ht := abs_lt.mp ((abs_le.mpr hp.1).trans_lt hs')
  have ha : 1+p.1 ≠ 0 := by linarith [ht.1]
  have hb : 1-p.1 ≠ 0 := by linarith [ht.2]
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun p : ℝ × ℝ => L (arcPhase r p.1)) p
  unfold arcPhase arcLog
  fun_prop (disch := assumption)

theorem weightedIntegral (n : ℕ) (hs : 0 ≤ s) (hs' : s < 1) :
    ContinuousOn ((fun d => L (phaseMean r n s d))) (spectrum ℝ D) ∧
    IntegrableOn (fun t => cfc (weightedKernel r L n t) D) (Icc (-s) s) ∧
    cfc ((fun d => L (phaseMean r n s d))) D = ∫ t in Icc (-s) s, cfc (weightedKernel r L n t) D := by
  have hc := weightedKernel_cont S r L n hs'
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (spectrum.isCompact (𝕜 := ℝ) D)).exists_bound_of_continuousOn hc
  have hi : IntegrableOn (fun _ => B) (Icc (-s) s) volume := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hb : ∀ᵐ t ∂volume.restrict (Icc (-s) s), ∀ d ∈ spectrum ℝ D, ‖weightedKernel r L n t d‖ ≤ B :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht d hd => hB (t,d) ⟨ht,hd⟩
  have he : EqOn (fun d => L (phaseMean r n s d)) (fun d => ∫ t in Icc (-s) s, weightedKernel r L n t d) (spectrum ℝ D) := by
    intro d hd
    dsimp only
    rw [phaseMean, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    · have hcont : ContinuousOn (fun t => arcPhase r t * (arcKernel n t d : ℂ)) (Icc (-s) s) := by
        intro t ht
        have hk := abs_lt.mp ((abs_le.mpr ht).trans_lt hs')
        have ha : 1+t ≠ 0 := by linarith [hk.1]
        have hn : 1-t ≠ 0 := by linarith [hk.2]
        refine ContinuousWithinAt.mul ?_ (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (((arcKernelCont S n hs').comp (show Continuous (fun t => (t,d)) by fun_prop).continuousOn
            (fun t ht => ⟨ht,hd⟩)) t ht))
        apply ContinuousAt.continuousWithinAt
        unfold arcPhase arcLog
        fun_prop (disch := assumption)
      rw [← L.integral_comp_comm (hcont.integrableOn_compact isCompact_Icc)]
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      change L (arcPhase r t * ↑(arcKernel n t d)) = _
      rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
      rfl
  rw [cfc_congr he]
  refine ⟨ContinuousOn.congr ?_ he, ?_⟩
  swap
  · exact ⟨integrableOn_cfc measurableSet_Icc _ _ D hc hb hi.hasFiniteIntegral
      (offset_selfadjoint S), cfc_setIntegral measurableSet_Icc _ _ D hc hb hi.hasFiniteIntegral
      (offset_selfadjoint S)⟩
  refine continuousOn_of_dominated (F := fun d t => weightedKernel r L n t d) ?_ ?_ hi ?_
  · intro d hd
    have ht : ContinuousOn (fun t => weightedKernel r L n t d) (Icc (-s) s) :=
      hc.comp (f := fun t => (t,d)) (by fun_prop)
        (fun t ht => ⟨ht,hd⟩)
    exact ht.aestronglyMeasurable measurableSet_Icc
  · exact fun d hd => hb.mono fun t h => h d hd
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
      hc.comp (f := fun d => (t,d)) (by fun_prop)
        (fun d hd => ⟨ht,hd⟩)

end
end Entropy
