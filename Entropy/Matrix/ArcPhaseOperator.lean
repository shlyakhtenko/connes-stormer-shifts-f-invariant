import Entropy.Matrix.ArcOperator
import Entropy.Matrix.ArcPhaseSeries

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S



variable (r : ℝ) (L : ℂ →L[ℝ] ℝ)

def phaseCoef (n : ℕ) (d : ℝ) := L (phaseMoment r n) * (arcF d * d^n * arcF d^4)
theorem phaseCoefCont (n : ℕ) : Continuous (phaseCoef r L n) := by
  unfold phaseCoef arcF
  fun_prop

theorem phaseCoefOp (n : ℕ) : cfc (phaseCoef r L n) D = L (phaseMoment r n) • (F * D^n * F^4) := by
  have ha := offset_selfadjoint S
  have h := arcF_cont.continuousOn (s := spectrum ℝ D)
  unfold phaseCoef
  rw [cfc_const_mul _ (fun d => arcF d * d^n * arcF d^4) D
        (by unfold arcF; fun_prop),
    cfc_mul (fun d => arcF d * d^n) (fun d => arcF d^4) D (by unfold arcF; fun_prop) (h.pow 4),
    cfc_mul arcF (fun d => d^n) D h (by fun_prop), cfc_pow arcF 4 D h ha,
    cfc_pow (fun d => d) n D, arcAbsolute]
  change L (phaseMoment r n) • (F * cfc (id : ℝ → ℝ) D ^ n * F^4) = _
  rw [cfc_id ℝ D ha]

theorem phaseOpGenerating :
    HasSum (fun n : ℕ => L (phaseMoment r n) • (F * D^n * F^4)) (cfc (fun d => L (phaseMoment r 0 * (arcPhase r d * ↑(arcF d^4)))) D) := by
  have ha := offset_selfadjoint S
  let f : ℕ → C(spectrum ℝ D, ℝ) := fun n =>
    ⟨(spectrum ℝ D).restrict (phaseCoef r L n), (phaseCoefCont r L n).continuousOn.restrict⟩
  have he (n : ℕ) : cfcHom ha (f n) = L (phaseMoment r n) • (F * D^n * F^4) := by
    rw [← phaseCoefOp S r L, cfc_apply _ D ha (phaseCoefCont r L n).continuousOn]
  have hs : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hsum : Summable f := by
    apply Summable.of_norm_bounded (((hs.mul_left 16).mul_left ‖F‖).mul_left (‖L‖ * Real.pi))
    intro n
    rw [← norm_cfcHom D _ ha, he, norm_smul, Real.norm_eq_abs, mul_assoc]
    have hb := phaseBound r n (le_refl (-1)) (by norm_num : (-1:ℝ) ≤ 1) (le_refl 1)
    refine mul_le_mul ?_
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (offset_four_bound S n) (norm_nonneg _)))
      (norm_nonneg _) (by positivity)
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  let g := fun d => L (phaseMoment r 0 * (arcPhase r d * ↑(arcF d^4)))
  have hg : (spectrum ℝ D).restrict g = ⇑(∑' n, f n) := by
    funext x
    rw [← ContinuousMap.tsum_apply hsum]
    have h := (phaseGeneratingClosed r (arcSpec S x.property)).map L L.continuous
    refine (h.congr_fun (g := fun n => f n x) ?_).tsum_eq.symm
    intro n
    symm
    change L (phaseMoment r n * (↑(arcF x * (x:ℝ)^n * arcF x^4) : ℂ)) = phaseCoef r L n x
    rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hc : ContinuousOn g (spectrum ℝ D) := continuousOn_iff_continuous_restrict.mpr
    (by rw [hg]; exact ContinuousMap.continuous _)
  change HasSum _ (cfc g D)
  rw [cfc_apply g D ha hc]
  have heq : (⟨_,hc.restrict⟩ : C(spectrum ℝ D, ℝ)) = ∑' n, f n :=
    ContinuousMap.ext (congrFun hg)
  rw [heq]
  exact (hsum.hasSum.map (cfcHom ha) (isometry_cfcHom (R := ℝ) D ha).continuous).congr_fun
    (fun n => (he n).symm)

theorem phaseOpNormalized :
    ∀ᶠ u : ℝ in 𝓝 0, HasSum
      (fun n : ℕ => L (phaseMoment u n / phaseMoment u 0) • (F * D^n * F^4))
      (cfc (fun d => L (arcPhase u d * ↑(arcF d^4))) D) := by
  filter_upwards [phaseMoment_near_zero] with u hu
  let T : ℂ →L[ℝ] ℂ := (phaseMoment u 0)⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have ht (z : ℂ) : (L.comp T) z = L (z / phaseMoment u 0) := by
    simp [T, div_eq_mul_inv, mul_comm]
  have he (z : ℂ) : phaseMoment u 0 * z / phaseMoment u 0 = z := by
    rw [mul_comm, mul_div_cancel_right₀ _ hu]
  simpa only [ht, he] using phaseOpGenerating S u (L.comp T)

end
end Entropy
