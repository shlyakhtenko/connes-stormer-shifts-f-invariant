import Entropy.Matrix.ArcPhase

namespace Entropy
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000

theorem bounded_log_ratio {x y : ℝ} (hy : 0 < y) (hle : y ≤ x) (hx : x ≤ 2) :
    x*y*(Real.log x - Real.log y)^2 ≤ 16 := by
  have hp := hy.trans_le hle
  have hq : 0 < x/y := by positivity
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq)
  rw [Real.log_sqrt hq.le] at h
  have hn := Real.log_nonneg ((one_le_div hy).mpr hle)
  rw [← Real.log_div hp.ne' hy.ne']
  calc
    _ ≤ x*y*(2 * Real.sqrt (x/y))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (by linarith) 2) (by positivity)
    _ = 4*x^2 := by rw [mul_pow,Real.sq_sqrt hq.le]; field_simp; ring
    _ ≤ 16 := by nlinarith

theorem offset_log_square {d : ℝ} (hd : |d| ≤ 1) :
    arcF d ^ 2 * (arcLog d)^2 ≤ 16 := by
  rcases hd.eq_or_lt with he|he
  · simp [arcF, ← sq_abs d, he]
  obtain ⟨hl,hr⟩ := abs_lt.mp he
  rw [arcF, Real.sq_sqrt (arcSq_pos he).le, arcLog,
    show 1-d^2 = (1+d)*(1-d) by ring]
  rcases le_total (1-d) (1+d) with h|h
  · exact bounded_log_ratio (by linarith) h (by linarith)
  rw [mul_comm (1+d), ← neg_sq, neg_sub]
  exact bounded_log_ratio (by linarith) h (by linarith)

theorem phase_remainder (x : ℝ) :
    ‖Complex.exp (↑x * Complex.I) - 1 - ↑x * Complex.I‖ ≤ 3*x^2 := by
  have he : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  rcases le_total |x| 1 with h|h
  · exact (Complex.norm_exp_sub_one_sub_id_le (he.le.trans h)).trans
      (by rw [he, sq_abs]; linarith [sq_nonneg x])
  have hp : ‖Complex.exp (↑x * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [hp, norm_one, he]
  nlinarith [sq_abs x]
end
end Entropy
