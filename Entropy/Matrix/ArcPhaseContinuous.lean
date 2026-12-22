import Entropy.Matrix.ArcPhaseGroup

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S



theorem phaseDamped_joint :
    Continuous (fun p : ℝ × ℝ => arcPhase p.1 p.2 * (↑(arcF p.2^4) : ℂ)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hd : arcF p.2 = 0
  · change Tendsto _ _ (𝓝 (arcPhase p.1 p.2 * (↑(arcF p.2^4) : ℂ)))
    rw [hd, zero_pow (by decide : 4 ≠ 0), Complex.ofReal_zero, mul_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_mul, arcPhase_norm, one_mul]
    simpa [hd, Function.comp_def] using
      ((Complex.continuous_ofReal.comp ((arcF_cont.pow 4).comp
        (continuous_snd (X := ℝ)))).norm.continuousAt (x := p)).tendsto
  have ha : 1 + p.2 ≠ 0 := by
    intro h
    rw [show p.2 = -1 by linarith] at hd
    norm_num [arcF] at hd
  have hb : 1 - p.2 ≠ 0 := by
    intro h
    rw [show p.2 = 1 by linarith] at hd
    norm_num [arcF] at hd
  unfold arcPhase arcLog arcF
  fun_prop (disch := assumption)

omit [Nontrivial H] in
theorem phaseRegularized_cont : Continuous (phaseRegularized S) := by
  have aux (L : ℂ →L[ℝ] ℝ) :
      Continuous (fun r => cfc (fun d => L (arcPhase r d * ↑(arcF d^4))) D) := by
    let f : C(ℝ × spectrum ℝ D, ℝ) :=
      ⟨fun p => L (arcPhase p.1 p.2 * ↑(arcF p.2^4)),
        L.continuous.comp (phaseDamped_joint.comp
          (show Continuous (fun p : ℝ × spectrum ℝ D => (p.1,(p.2:ℝ))) by fun_prop))⟩
    have ha := offset_selfadjoint S
    have he (r : ℝ) : cfc (fun d => L (arcPhase r d * ↑(arcF d^4))) D =
        cfcHom ha (f.curry r) := by
      exact cfc_apply _ D ha (L.continuous.comp (phaseDamped_cont r)).continuousOn
    simp_rw [he]
    exact (isometry_cfcHom (R := ℝ) D ha).continuous.comp f.curry.continuous
  exact (aux Complex.reCLM).add (continuous_const.smul (aux Complex.imCLM))

theorem modularPhase_strong (v : H) : Continuous (fun r => modularPhase S r v) := by
  refine continuous_iff_continuousAt.mpr fun r => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hy⟩ := (dense_offset_test S).exists_dist_lt v (show 0 < ε / 3 by positivity)
  have hc : Continuous (fun t => phaseRegularized S t y) :=
    (phaseRegularized_cont S).clm_apply continuous_const
  filter_upwards [Metric.tendsto_nhds.mp (hc.continuousAt (x := r)).tendsto
    (ε / 3) (by positivity)] with t ht
  have he (u : ℝ) : dist (modularPhase S u v) (phaseRegularized S u y) < ε / 3 := by
    rw [← modularPhase_apply, dist_eq_norm, ← map_sub, modularPhase_norm, ← dist_eq_norm]
    exact hy
  exact lt_of_le_of_lt (dist_triangle4 _ (phaseRegularized S t y) (phaseRegularized S r y) _)
    (by linarith [he t, he r, dist_comm (phaseRegularized S r y) (modularPhase S r v)])
theorem modularPhase_star (r : ℝ) : star (modularPhase S r) = modularPhase S (-r) := by
  have h : star (modularPhase S r) * modularPhase S r = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (modularPhase_norm S r)
  calc
    _ = star (modularPhase S r) * (modularPhase S r * modularPhase S (-r)) := by
      rw [(modularPhase_inverse S r).2, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

theorem modularPhase_unitary (r : ℝ) : modularPhase S r ∈ unitary (H →L[ℂ] H) := by
  constructor <;> rw [modularPhase_star]
  · exact (modularPhase_inverse S r).1
  · exact (modularPhase_inverse S r).2
end
end Entropy
