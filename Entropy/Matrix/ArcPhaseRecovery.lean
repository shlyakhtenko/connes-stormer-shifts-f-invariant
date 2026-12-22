import Entropy.Matrix.ArcPhaseLimit
namespace Entropy
noncomputable section
open Set MeasureTheory Filter Topology
set_option maxHeartbeats 800000
variable {d e : ℝ}

def phasePairKernel (t d e : ℝ) :=
  arcF d * arcF e / (1 - d*e + t*(d-e)) * (arcF t)⁻¹

theorem phasePair_eq (t : ℝ) (hd : |d| < 1) (he : |e| < 1) :
    phasePairKernel t d e = arcKernel 0 t (arcK d (-e)) := by
  have hn : |-e| < 1 := by rwa [abs_neg]
  have hp := arcDen_pos hd.le hn
  have hf : arcF (arcK d (-e)) = arcF d * arcF e / (1 + -e*d) := by
    unfold arcF
    rw [arcK_sq hd hn, Real.sqrt_div (mul_pos (arcSq_pos hd) (arcSq_pos hn)).le,
      Real.sqrt_mul (arcSq_pos hd).le, Real.sqrt_sq hp.le, neg_sq]
  unfold phasePairKernel arcKernel
  rw [pow_zero, one_mul, hf, div_eq_mul_inv (arcF d * arcF e / _), div_eq_mul_inv (arcF d * arcF e) (1 + -e*d),
    mul_assoc (arcF d * arcF e), ← mul_inv, ← div_eq_mul_inv, arcK, mul_add, mul_one,
    mul_left_comm (1 + -e*d) t, mul_div_cancel₀ _ hp.ne']
  congr 2
  ring

theorem phasePair_recovery (r : ℝ) (hd : |d| < 1) (he : |e| < 1) :
    (∫ t in (-1:ℝ)..1, arcPhase r t * (phasePairKernel t d e : ℂ)) =
      arcPhase r (-d) * arcPhase r e * phaseMoment r 0 := by
  have hn : |-e| < 1 := by rwa [abs_neg]
  simp_rw [phasePair_eq _ hd he]
  rw [phaseResolvent r (arcK_lt hd hn),
    show -arcK d (-e) = arcK (-d) e by unfold arcK; rw [← neg_div]; ring,
    arcPhase_comp r (by rwa [abs_neg]) he]

theorem phasePair_normalized (hd : |d| < 1) (he : |e| < 1) :
    ∀ᶠ r : ℝ in 𝓝 0, (∫ t in (-1:ℝ)..1, arcPhase r t * (phasePairKernel t d e : ℂ)) /
      phaseMoment r 0 = arcPhase r (-d) * arcPhase r e := by
  filter_upwards [phaseMoment_near_zero] with r hr
  rw [phasePair_recovery r hd he, mul_div_cancel_right₀ _ hr]
end
end Entropy
