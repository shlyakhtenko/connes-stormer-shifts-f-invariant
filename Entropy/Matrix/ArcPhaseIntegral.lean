import Entropy.Matrix.ArcWeightedIntegral

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 650000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S


variable {s : ℝ}

theorem phaseIntegral (r : ℝ) (n : ℕ) (hs : 0 ≤ s) (hs' : s < 1) :
    IntegrableOn (fun t => arcPhase r t • cfc (arcKernel n t) D) (Icc (-s) s) ∧
    phaseCalc S (phaseMean r n s) =
      ∫ t in Icc (-s) s, arcPhase r t • cfc (arcKernel n t) D := by
  obtain ⟨_,ha,ea⟩ := weightedIntegral S r Complex.reCLM n hs hs'
  obtain ⟨_,hb,eb⟩ := weightedIntegral S r Complex.imCLM n hs hs'
  have he : (fun t => arcPhase r t • cfc (arcKernel n t) D) =ᵐ[volume.restrict (Icc (-s) s)]
      (fun t => cfc (weightedKernel r Complex.reCLM n t) D +
        Complex.I • cfc (weightedKernel r Complex.imCLM n t) D) := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_
    have hc : ContinuousOn (arcKernel n t) (spectrum ℝ D) :=
      (arcKernelCont S n hs').comp (f := fun d => (t,d)) (by fun_prop) (fun d hd => ⟨ht,hd⟩)
    dsimp only
    unfold weightedKernel
    rw [cfc_const_mul _ (arcKernel n t) D hc, cfc_const_mul _ (arcKernel n t) D hc]
    change _ = (arcPhase r t).re • _ + Complex.I • ((arcPhase r t).im • _)
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, mul_comm Complex.I, ← add_smul,
      Complex.re_add_im]
  have hi : Integrable (fun t => Complex.I • cfc (weightedKernel r Complex.imCLM n t) D)
      (volume.restrict (Icc (-s) s)) := Integrable.smul Complex.I hb
  refine ⟨(Integrable.add ha hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add ha hi, integral_smul, ← ea, ← eb]
  rfl
end
end Entropy
