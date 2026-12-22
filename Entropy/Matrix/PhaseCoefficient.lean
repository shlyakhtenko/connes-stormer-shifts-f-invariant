import Entropy.Matrix.PhaseWindowCalc

namespace Entropy
open Filter Set ClosedSubmodule
open scoped InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S
theorem log_commutes_absolute (n : ℕ) (x : H) :
    standardLogApprox S n (F x) = F (standardLogApprox S n x) := by
  rw [standard_log_offset]
  exact cfc_intertwine_on D D F (offset_selfadjoint S) (offset_selfadjoint S)
    (fun y => congrArg (fun A : H →L[ℂ] H => A y) (offset_commute S).symm.eq)
    (s := spectrum ℝ D) (Set.Subset.refl _) (Set.Subset.refl _) (window_cont_spec S n) x

omit [Nontrivial H] in
theorem log_coefficient_real (n : ℕ) (x : H) :
    (↑⟪x,standardLogApprox S n x⟫_ℝ : ℂ) = ⟪x,standardLogApprox S n x⟫_ℂ := by
  have h : IsSelfAdjoint (standardLogApprox S n) := cfc_predicate _ _
  rw [inner_real_eq_re_inner, ← Complex.conj_eq_iff_re, inner_conj_symm]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h) x x

theorem phase_coefficient_error (y : H) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    ‖⟪F y,modularPhase S t (F y)⟫_ℂ - ⟪F y,F y⟫_ℂ -
      ((t:ℂ)*Complex.I) * ↑⟪F y,standardLogApprox S n (F y)⟫_ℝ‖ ≤
      2 * (48*t^2 + t*(4/(n:ℝ))) * ‖y‖^2 := by
  let A := modularPhase S t - 1 - ((t:ℂ)*Complex.I) • standardLogApprox S n
  have hU (x : H) : modularPhase S t (F x) = F (modularPhase S t x) :=
    modular_phase_intertwine S S F
      (fun u => congrArg (fun B : H →L[ℂ] H => B u) (offset_commute S).symm.eq) t x
  have ha (x : H) : A (F x) = F (A x) := by
    simp only [A, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply, map_sub, map_smul, hU, log_commutes_absolute]
  have he : ⟪F y,A (F y)⟫_ℂ = ⟪y,(A * F^2) y⟫_ℂ := by
    rw [absolute_symmetric, ← ha, pow_two, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply]
  rw [log_coefficient_real, ← inner_smul_right, ← inner_sub_right, ← inner_sub_right]
  change ‖⟪F y,A (F y)⟫_ℂ‖ ≤ _
  rw [he]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (((A * F^2).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (phase_operator_error S ht hn) (norm_nonneg _)))
      (norm_nonneg _)).trans (by ring_nf; exact le_rfl))

theorem phase_rate_of_window_limit (x : H) (hx : ∃ y, F y = x) {d : ℝ}
    (h : Tendsto (fun n => ⟪x,standardLogApprox S n x⟫_ℝ) atTop (𝓝 d)) :
    phaseRate x (modularPhase S) d := by
  obtain ⟨y,rfl⟩ := hx
  have h₀ (t : ℝ) (ht : 0 < t) :
      ‖⟪F y,modularPhase S t (F y)⟫_ℂ - ⟪F y,F y⟫_ℂ -
        ((t:ℂ)*Complex.I) * ↑d‖ ≤ 2 * (48*t^2) * ‖y‖^2 := by
    have hn : Tendsto (fun n : ℕ => (4:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hr := (((hn.const_mul t).const_add (48*t^2)).const_mul 2).mul_const (‖y‖^2)
    rw [mul_zero,add_zero] at hr
    have hl := (((Complex.continuous_ofReal.tendsto _).comp h).const_mul
      ((t:ℂ)*Complex.I)).const_sub (⟪F y,modularPhase S t (F y)⟫_ℂ - ⟪F y,F y⟫_ℂ)
    exact le_of_tendsto_of_tendsto hl.norm hr
      ((eventually_gt_atTop 0).mono fun _ ha => phase_coefficient_error S y ht ha)
  have hu : Tendsto (fun t : ℝ => 96*t*‖y‖^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul 96).mul_const (‖y‖^2)
  unfold phaseRate
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [div_sub' ht', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
    div_le_iff₀ ht]
  convert h₀ t ht using 1
  · congr 1
    ring
  · ring
end
end Entropy
