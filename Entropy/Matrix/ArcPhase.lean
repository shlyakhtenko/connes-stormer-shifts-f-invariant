import Entropy.Matrix.ArcLimit
namespace Entropy
noncomputable section
open Set MeasureTheory Filter Topology
set_option maxHeartbeats 800000
variable {d t s : ℝ}

def arcLog (d : ℝ) := Real.log (1+d) - Real.log (1-d)
def arcPhase (r d : ℝ) : ℂ := Complex.exp (↑(r * arcLog d) * Complex.I)
def phaseDensity (r : ℝ) (n : ℕ) (t : ℝ) := arcPhase r t * (arcDensity n t : ℂ)
def phaseMoment (r : ℝ) (n : ℕ) := ∫ t in (-1:ℝ)..1, phaseDensity r n t
def phaseMean (r : ℝ) (n : ℕ) (s d : ℝ) :=
  ∫ t in -s..s, arcPhase r t * (arcKernel n t d : ℂ)

theorem arcPhase_norm (r d : ℝ) : ‖arcPhase r d‖ = 1 := by
  simp [arcPhase, Complex.norm_exp]

theorem arcPhase_neg_mul (r d : ℝ) : arcPhase r (-d) * arcPhase r d = 1 := by
  have h : arcLog (-d) = -arcLog d := by simp [arcLog, sub_eq_add_neg, add_comm]
  simp [arcPhase, h, ← Complex.exp_add]

theorem arcPhase_comp (r : ℝ) (hd : |d| < 1) (ht : |t| < 1) :
    arcPhase r (arcK d t) = arcPhase r d * arcPhase r t := by
  have p := (arcDen_pos hd.le ht).ne'
  obtain ⟨a,b⟩ := abs_lt.mp hd
  obtain ⟨c,e⟩ := abs_lt.mp ht
  have h : arcLog (arcK d t) = arcLog d + arcLog t := by
    unfold arcLog
    rw [show 1 + arcK d t = (1+d)*(1+t)/(1+t*d) by unfold arcK; rw [eq_div_iff p, add_mul, div_mul_cancel₀ _ p]; ring,
      show 1 - arcK d t = (1-d)*(1-t)/(1+t*d) by unfold arcK; rw [sub_div' p]; ring,
      Real.log_div (mul_ne_zero (by linarith) (by linarith)) p,
      Real.log_div (mul_ne_zero (by linarith) (by linarith)) p,
      Real.log_mul (by linarith) (by linarith), Real.log_mul (by linarith) (by linarith)]
    ring
  rw [arcPhase, arcPhase, arcPhase, h, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phaseDensityInt (r : ℝ) (n : ℕ) :
    IntervalIntegrable (phaseDensity r n) volume (-1) 1 := by
  rw [intervalIntegrable_iff]
  apply (intervalIntegrable_iff.mp (arcDensityInt n)).norm.mono'
  · unfold phaseDensity arcPhase arcLog arcDensity arcF
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards with t
    simp [phaseDensity, arcPhase_norm, Real.norm_eq_abs]

theorem phaseSub (r : ℝ) (n : ℕ) (hd : |d| < 1) (hs : 0 ≤ s) (hs' : s < 1) :
    phaseMean r n s d = arcPhase r (-d) *
      ∫ u in arcK d (-s)..arcK d s, phaseDensity r n u := by
  have h : ∀ x ∈ uIcc (-s) s, HasDerivAt (arcK d) (arcDer d x) x :=
    fun _ hx => arcK_der hd (arcInterior hs hs' hx)
  have h' : ContinuousOn (arcDer d) (uIcc (-s) s) := by
    unfold arcDer
    exact continuousOn_const.div (by fun_prop) (fun t ht =>
      (pow_pos (arcDen_pos hd.le (arcInterior hs hs' ht)) _).ne')
  have hg : ContinuousOn (phaseDensity r n) (arcK d '' uIcc (-s) s) := by
    rintro _ ⟨x,hx,rfl⟩
    have q := arcK_lt hd (arcInterior hs hs' hx)
    have hp := (Real.sqrt_pos.2 (arcSq_pos q)).ne'
    have ha : 1 + arcK d x ≠ 0 := by linarith [(abs_lt.mp q).1]
    have hb : 1 - arcK d x ≠ 0 := by linarith [(abs_lt.mp q).2]
    apply ContinuousAt.continuousWithinAt
    unfold phaseDensity arcPhase arcLog arcDensity arcF
    fun_prop (disch := assumption)
  rw [← intervalIntegral.integral_deriv_smul_comp' h h' hg,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  have ht := arcInterior hs hs' hx
  simp only [Function.comp_apply, phaseDensity, arcKernel_eq n hd ht,
    arcPhase_comp r hd ht, Complex.real_smul, Complex.ofReal_mul]
  linear_combination -arcPhase r x * (arcDensity n (arcK d x) : ℂ) *
    (arcDer d x : ℂ) * arcPhase_neg_mul r d
end
end Entropy
