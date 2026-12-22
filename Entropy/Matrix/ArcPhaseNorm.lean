import Entropy.Matrix.ArcPhaseOperator

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S



def phaseRegularized (r : ℝ) :=
  cfc (fun d => (arcPhase r d * ↑(arcF d^4)).re) D +
  Complex.I • cfc (fun d => (arcPhase r d * ↑(arcF d^4)).im) D

theorem phaseRegularized_series :
    ∀ᶠ r : ℝ in 𝓝 0, HasSum
      (fun n : ℕ => (phaseMoment r n / phaseMoment r 0) • (F * D^n * F^4))
      (phaseRegularized S r) := by
  filter_upwards [phaseOpNormalized S Complex.reCLM, phaseOpNormalized S Complex.imCLM]
    with r hr hi
  refine (hr.add (hi.const_smul Complex.I)).congr_fun ?_
  intro n
  let z := phaseMoment r n / phaseMoment r 0
  let A := F * D^n * F^4
  change z • A = z.re • A + Complex.I • (z.im • A)
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, mul_comm Complex.I,
    ← add_smul, Complex.re_add_im]

theorem phaseDamped_cont (r : ℝ) :
    Continuous (fun d => arcPhase r d * (↑(arcF d^4) : ℂ)) := by
  refine continuous_iff_continuousAt.mpr fun d => ?_
  by_cases hd : arcF d = 0
  · change Tendsto _ _ (𝓝 (arcPhase r d * (↑(arcF d^4) : ℂ)))
    rw [hd, zero_pow (by decide : 4 ≠ 0), Complex.ofReal_zero, mul_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_mul, arcPhase_norm, one_mul]
    simpa [hd] using ((Complex.continuous_ofReal.comp (arcF_cont.pow 4)).norm.continuousAt (x := d)).tendsto
  have ha : 1 + d ≠ 0 := by
    intro h
    rw [show d = -1 by linarith] at hd
    norm_num [arcF] at hd
  have hb : 1 - d ≠ 0 := by
    intro h
    rw [show d = 1 by linarith] at hd
    norm_num [arcF] at hd
  unfold arcPhase arcLog arcF
  fun_prop (disch := assumption)

theorem phaseRegularized_square (r : ℝ) :
    star (phaseRegularized S r) * phaseRegularized S r = star (F^4) * F^4 := by
  let f := fun d => (arcPhase r d * ↑(arcF d^4)).re
  let g := fun d => (arcPhase r d * ↑(arcF d^4)).im
  have hf : ContinuousOn f (spectrum ℝ D) := (Complex.continuous_re.comp (phaseDamped_cont r)).continuousOn
  have hg : ContinuousOn g (spectrum ℝ D) := (Complex.continuous_im.comp (phaseDamped_cont r)).continuousOn
  have hfg : cfc f D * cfc g D = cfc g D * cfc f D := by
    rw [← cfc_mul f g D hf hg, ← cfc_mul g f D hg hf]
    simp only [mul_comm]
  have hh : (fun x => f x * f x + g x * g x) = fun x => arcF x^4 * arcF x^4 := by
    funext x
    unfold f g
    rw [← Complex.normSq_apply, ← Complex.sq_norm, norm_mul, arcPhase_norm,
      one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  have ha : IsSelfAdjoint (F^4) := by
    rw [← arcAbsolute]
    exact (show IsSelfAdjoint (cfc arcF D) from cfc_predicate _ _).pow 4
  change star (cfc f D + Complex.I • cfc g D) * _ = _
  unfold phaseRegularized
  rw [star_add, star_smul, (show IsSelfAdjoint (cfc f D) from cfc_predicate _ _).star_eq,
    (show IsSelfAdjoint (cfc g D) from cfc_predicate _ _).star_eq, ha.star_eq,
    Complex.star_def, Complex.conj_I]
  change (_ + _) * (cfc f D + Complex.I • cfc g D) = _
  rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, hfg]
  rw [show ∀ a b c : H →L[ℂ] H, a + b + (-b + c) = a + c by intros; abel,
    ← cfc_mul f f D hf hf, ← cfc_mul g g D hg hg,
    ← cfc_add D (fun x => f x * f x) (fun x => g x * g x) (hf.mul hf) (hg.mul hg), hh,
    cfc_mul (fun x => arcF x^4) (fun x => arcF x^4) D (arcF_cont.continuousOn.pow 4) (arcF_cont.continuousOn.pow 4),
    cfc_pow arcF 4 D arcF_cont.continuousOn (offset_selfadjoint S), arcAbsolute]

theorem phaseRegularized_norm (r : ℝ) (v : H) :
    ‖phaseRegularized S r v‖ = ‖(F^4) v‖ := by
  have h := congrArg (fun A : H →L[ℂ] H => RCLike.re ⟪v,A v⟫_ℂ) (phaseRegularized_square S r)
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (phaseRegularized S r v), norm_nonneg ((F^4) v)]
def modularPhase (r : ℝ) := (phaseRegularized S r).toLinearMap.extendOfNorm (F^4 : H →L[ℂ] H).toLinearMap

theorem modularPhase_apply (r : ℝ) (v : H) :
    modularPhase S r ((F^4) v) = phaseRegularized S r v := by
  apply LinearMap.extendOfNorm_eq (f := (phaseRegularized S r).toLinearMap)
    (e := (F^4 : H →L[ℂ] H).toLinearMap) (dense_offset_test S)
  exact ⟨1, fun x => by rw [one_mul]; exact (phaseRegularized_norm S r x).le⟩

theorem modularPhase_norm (r : ℝ) (v : H) : ‖modularPhase S r v‖ = ‖v‖ := by
  have he : (fun x => ‖modularPhase S r x‖) = (fun x : H => ‖x‖) := by
    apply (dense_offset_test S).equalizer (by fun_prop) (by fun_prop)
    funext x
    exact (congrArg norm (modularPhase_apply S r x)).trans (phaseRegularized_norm S r x)
  exact congrFun he v
end
end Entropy
