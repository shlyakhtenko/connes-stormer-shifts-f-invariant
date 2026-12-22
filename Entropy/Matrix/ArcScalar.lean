import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Entropy
noncomputable section
open Set MeasureTheory Filter Topology
set_option maxHeartbeats 800000

def arcK (d t : ℝ) := (d+t)/(1+t*d)
def arcF (x : ℝ) := Real.sqrt (1-x^2)
def arcDensity (n : ℕ) (x : ℝ) := x^n * (arcF x)⁻¹
def arcKernel (n : ℕ) (t d : ℝ) := arcK d t ^ n * arcF d / (1+t*d) * (arcF t)⁻¹
def arcMean (n : ℕ) (s d : ℝ) := ∫ t in -s..s, arcKernel n t d
def arcMoment (n : ℕ) := ∫ t in (-1:ℝ)..1, arcDensity n t

variable {d t s : ℝ}
theorem arcDen_pos (hd : |d| ≤ 1) (ht : |t| < 1) : 0 < 1+t*d := by
  have h : |t*d| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg t) hd) ht
  linarith [(abs_lt.mp h).1]

theorem arcSq_pos (ht : |t| < 1) : 0 < 1-t^2 := by
  nlinarith [sq_abs t, abs_nonneg t]

theorem arcK_sq (hd : |d| < 1) (ht : |t| < 1) :
    1 - arcK d t ^ 2 = (1-d^2)*(1-t^2)/(1+t*d)^2 := by
  have h := arcDen_pos hd.le ht
  unfold arcK
  rw [div_pow, sub_div' (pow_pos h 2).ne']
  congr 1
  ring

theorem arcK_lt (hd : |d| < 1) (ht : |t| < 1) : |arcK d t| < 1 := by
  have h : 0 < 1 - arcK d t ^ 2 := by
    rw [arcK_sq hd ht]
    exact div_pos (mul_pos (arcSq_pos hd) (arcSq_pos ht)) (pow_pos (arcDen_pos hd.le ht) _)
  nlinarith [sq_abs (arcK d t)]

def arcDer (d t : ℝ) := (1-d^2)/(1+t*d)^2

theorem arcK_der (hd : |d| < 1) (ht : |t| < 1) :
    HasDerivAt (arcK d) (arcDer d t) t := by
  have h := arcDen_pos hd.le ht
  convert ((hasDerivAt_id' t).const_add d).div
    (((hasDerivAt_id' t).mul_const d).const_add 1) h.ne' using 1
  unfold arcDer
  ring

theorem arcKernel_eq (n : ℕ) (hd : |d| < 1) (ht : |t| < 1) :
    arcKernel n t d = arcDensity n (arcK d t) * arcDer d t := by
  have h := arcDen_pos hd.le ht
  have p := arcSq_pos hd
  have q := arcSq_pos ht
  unfold arcKernel arcDensity arcDer arcF
  rw [arcK_sq hd ht, Real.sqrt_div (mul_pos p q).le, Real.sqrt_mul p.le, Real.sqrt_sq h.le]
  have hp := Real.sqrt_pos.2 p
  have hq := Real.sqrt_pos.2 q
  field_simp
  rw [Real.sq_sqrt p.le]

theorem arcInterior (hs : 0 ≤ s) (hs' : s < 1) (ht : t ∈ uIcc (-s) s) : |t| < 1 := by
  rw [uIcc_of_le (by linarith)] at ht
  exact lt_of_le_of_lt (abs_le.mpr ht) hs'

theorem arcSub (n : ℕ) (hd : |d| < 1) (hs : 0 ≤ s) (hs' : s < 1) :
    arcMean n s d = ∫ u in arcK d (-s)..arcK d s, arcDensity n u := by
  have h : ∀ x ∈ uIcc (-s) s, HasDerivAt (arcK d) (arcDer d x) x :=
    fun _ hx => arcK_der hd (arcInterior hs hs' hx)
  have h' : ContinuousOn (arcDer d) (uIcc (-s) s) := by
    unfold arcDer
    exact continuousOn_const.div (by fun_prop) (fun t ht =>
      (pow_pos (arcDen_pos hd.le (arcInterior hs hs' ht)) _).ne')
  have hg : ContinuousOn (arcDensity n) (arcK d '' uIcc (-s) s) := by
    unfold arcDensity arcF
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) ?_)
    rintro _ ⟨x,hx,rfl⟩
    exact (Real.sqrt_pos.2 (arcSq_pos (arcK_lt hd (arcInterior hs hs' hx)))).ne'
  rw [← intervalIntegral.integral_comp_mul_deriv' h h' hg]
  exact intervalIntegral.integral_congr (fun _ ht => arcKernel_eq n hd (arcInterior hs hs' ht))

end
end Entropy
