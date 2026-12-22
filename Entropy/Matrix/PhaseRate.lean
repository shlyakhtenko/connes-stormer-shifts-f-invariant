import Entropy.Matrix.ColumnPhase

namespace Entropy
noncomputable section
open Filter
open scoped InnerProductSpace Topology ComplexConjugate
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def phaseRate (v : H) (U : ℝ → H →L[ℂ] H) (d : ℝ) : Prop :=
  Tendsto (fun t : ℝ => (⟪v,U t v⟫_ℂ - ⟪v,v⟫_ℂ) / (t : ℂ))
    (𝓝[>] 0) (𝓝 ((d:ℂ) * Complex.I))

def phaseQuotient (U V : ℝ → H →L[ℂ] H) (t : ℝ) := U t * star (V t)

omit [CompleteSpace H] in
theorem phase_rate_energy (v : H) (U : ℝ → H →L[ℂ] H) {d : ℝ}
    (hu : ∀ t, ‖U t v‖ = ‖v‖) (h : phaseRate v U d) :
    Tendsto (fun t : ℝ => ‖v - U t v‖^2 / t) (𝓝[>] 0) (𝓝 0) := by
  have hr := (Complex.continuous_re.tendsto _).comp h
  have he (t : ℝ) : ‖v - U t v‖^2 / t =
      -2 * ((⟪v,U t v⟫_ℂ - ⟪v,v⟫_ℂ) / (t : ℂ)).re := by
    rw [norm_sub_sq (𝕜 := ℂ), hu, Complex.div_ofReal_re, Complex.sub_re,
      show (⟪v,v⟫_ℂ).re = ‖v‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) v]
    change (‖v‖^2 - 2 * (⟪v,U t v⟫_ℂ).re + ‖v‖^2) / t = _
    ring
  simp_rw [he]
  simpa [Function.comp_def] using hr.const_mul (-2:ℝ)

omit [CompleteSpace H] in
theorem phase_cross_zero (v : H) (U V : ℝ → H →L[ℂ] H)
    (hu : Tendsto (fun t : ℝ => ‖v - U t v‖^2 / t) (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t : ℝ => ‖v - V t v‖^2 / t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ => ⟪v - U t v,v - V t v⟫_ℂ / (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa only [zero_add] using hu.add hv)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ← add_div]
  exact div_le_div_of_nonneg_right ((norm_inner_le_norm _ _).trans
    (by nlinarith [sq_nonneg (‖v - U t v‖ - ‖v - V t v‖)])) ht.le
theorem phase_rate_star (v : H) (U : ℝ → H →L[ℂ] H) {d : ℝ}
    (h : phaseRate v U d) : phaseRate v (fun t => star (U t)) (-d) := by
  have hc := (Complex.continuous_conj.tendsto _).comp h
  simpa only [phaseRate, Function.comp_def, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
    inner_conj_symm, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] using hc

theorem phase_rate_quotient (v : H) (U V : ℝ → H →L[ℂ] H) {a b : ℝ}
    (hu : ∀ t, U t ∈ unitary (H →L[ℂ] H)) (hv : ∀ t, V t ∈ unitary (H →L[ℂ] H))
    (ha : phaseRate v U a) (hb : phaseRate v V b) :
    phaseRate v (phaseQuotient U V) (a-b) := by
  have hn (X : ℝ → H →L[ℂ] H) (hx : ∀ t, X t ∈ unitary (H →L[ℂ] H)) (t : ℝ) :
      ‖star (X t) v‖ = ‖v‖ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr
      (show star (star (X t)) * star (X t) = 1 by rw [star_star]; exact (hx t).2) v
  have he := phase_cross_zero v (fun t => star (U t)) (fun t => star (V t))
    (phase_rate_energy v _ (hn U hu) (phase_rate_star v U ha))
    (phase_rate_energy v _ (hn V hv) (phase_rate_star v V hb))
  have h := (Filter.Tendsto.add ha (phase_rate_star v V hb)).add he
  rw [add_zero, ← add_mul, Complex.ofReal_neg, ← sub_eq_add_neg, ← Complex.ofReal_sub] at h
  refine h.congr (fun t => ?_)
  simp only [phaseQuotient, ContinuousLinearMap.mul_apply, inner_sub_left, inner_sub_right,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  ring

omit [CompleteSpace H] in
theorem phase_rate_unique {v : H} {U : ℝ → H →L[ℂ] H} {a b : ℝ}
    (ha : phaseRate v U a) (hb : phaseRate v U b) : a = b :=
  Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (tendsto_nhds_unique ha hb))

end
end Entropy
