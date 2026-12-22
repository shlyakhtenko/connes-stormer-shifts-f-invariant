import Entropy.Matrix.OffsetSquare
import Entropy.Matrix.OffsetWindow

namespace Entropy
noncomputable section
open Set Filter
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1200000

def phaseErrorFn (t : ℝ) (n : ℕ) (d : ℝ) :=
  (arcPhase t d - 1 - ((t:ℂ)*Complex.I) * ↑(offsetWindow n d)) * ↑(arcF d ^ 2)

theorem phase_error_bound {t d : ℝ} (ht : 0 < t) (hd : |d| ≤ 1) {n : ℕ} (hn : 0 < n) :
    ‖phaseErrorFn t n d‖ ≤ 48*t^2 + t*(4/(n:ℝ)) := by
  let a := arcLog d
  let b := offsetWindow n d
  have he : arcPhase t d - 1 - ((t:ℂ)*Complex.I) * ↑b =
      (Complex.exp (↑(t*a) * Complex.I) - 1 - ↑(t*a) * Complex.I) -
        ((t:ℂ)*Complex.I) * ↑(b-a) := by
    unfold arcPhase a
    push_cast
    ring
  have h₁ : ‖arcPhase t d - 1 - ((t:ℂ)*Complex.I) * ↑b‖ ≤
      3*(t*a)^2 + t*|b-a| := by
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add (phase_remainder _) ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos ht]
  rw [phaseErrorFn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (arcF d))).trans ?_
  have hs : arcF d ^ 2 * a^2 ≤ 16 := offset_log_square hd
  have hw : arcF d ^ 2 * |b-a| ≤ 4 / (n:ℝ) := offset_window_error hd hn
  linear_combination 3*t^2 * hs + t * hw

theorem phase_square_cont (r : ℝ) :
    Continuous (fun d => arcPhase r d * (↑(arcF d^2) : ℂ)) := by
  refine continuous_iff_continuousAt.mpr fun d => ?_
  by_cases hd : arcF d = 0
  · change Tendsto _ _ (𝓝 (arcPhase r d * (↑(arcF d^2) : ℂ)))
    rw [hd, zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, mul_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_mul, arcPhase_norm, one_mul]
    simpa [hd] using ((Complex.continuous_ofReal.comp (arcF_cont.pow 2)).norm.continuousAt (x := d)).tendsto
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

end
end Entropy
