import Entropy.Matrix.TraceAbsoluteRange
import Entropy.Matrix.ArakiValue

namespace Entropy
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

def offsetScale (d : ℝ) := (2:ℝ)⁻¹ * (d+1)
def offsetWindow (n : ℕ) (d : ℝ) := logWindow (logCut n) (1-logCut n) (offsetScale d)

theorem offset_scale_mem {d : ℝ} (hd : |d| ≤ 1) : offsetScale d ∈ Icc (0:ℝ) 1 := by
  unfold offsetScale
  constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2]

theorem log_regularization_error {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    x * |Real.log (1+(n:ℝ)*x) - Real.log ((n:ℝ)*x)| ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ)*x := by positivity
  have he : (1+(n:ℝ)*x)/((n:ℝ)*x) = 1 + 1/((n:ℝ)*x) := by field_simp; ring
  rw [← Real.log_div (by positivity) hp.ne', he,
    abs_of_nonneg (Real.log_nonneg (by linarith [one_div_pos.mpr hp]))]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by positivity : 0 < 1 + 1/((n:ℝ)*x))) hx.le).trans (by field_simp; linarith)

theorem offset_window_error {d : ℝ} (hd : |d| ≤ 1) {n : ℕ} (hn : 0 < n) :
    arcF d ^ 2 * |offsetWindow n d - arcLog d| ≤ 4 / (n:ℝ) := by
  rcases hd.eq_or_lt with he|he
  · have hz : arcF d = 0 := by unfold arcF; rw [← sq_abs d, he]; simp
    rw [hz, zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  let u := offsetScale d
  obtain ⟨hl,hr⟩ := abs_lt.mp he
  have hu : 0 < u := by unfold u offsetScale; linarith
  have hv : 0 < 1-u := by unfold u offsetScale; linarith
  have hc : arcF d ^ 2 = 4*u*(1-u) := by
    rw [arcF, Real.sq_sqrt (arcSq_pos he).le]
    unfold u offsetScale
    ring
  have hh : arcLog d = Real.log ((n:ℝ)*u) - Real.log ((n:ℝ)*(1-u)) := by
    unfold arcLog
    rw [← Real.log_div (by linarith) (by linarith), ← Real.log_div (by positivity) (by positivity)]
    congr 1
    rw [div_eq_div_iff (by linarith) (by positivity)]
    unfold u offsetScale
    ring
  rw [hc, hh, offsetWindow, log_window_regularization n (offset_scale_mem hd), regularizedLog,
    sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ 4*u*(1-u))).trans ?_
  have ha := mul_le_mul_of_nonneg_left (log_regularization_error hu hn) hv.le
  have hb := mul_le_mul_of_nonneg_left (log_regularization_error hv hn) hu.le
  change 4*u*(1-u) * (|Real.log (1+n*u) - Real.log (n*u)| +
    |Real.log (1+n*(1-u)) - Real.log (n*(1-u))|) ≤ _
  linear_combination 4 * ha + 4 * hb
end
end Entropy
