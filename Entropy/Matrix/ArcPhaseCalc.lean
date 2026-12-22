import Entropy.Matrix.ArcPhaseIntegral

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S




omit [Nontrivial H] in
theorem phaseCalc_mul_on {f g : ℝ → ℂ} (hf : ContinuousOn f (spectrum ℝ D))
    (hg : ContinuousOn g (spectrum ℝ D)) :
    phaseCalc S f * phaseCalc S g = phaseCalc S (fun d => f d * g d) := by
  let a := fun d => (f d).re
  let b := fun d => (f d).im
  let c := fun d => (g d).re
  let e := fun d => (g d).im
  have ha : ContinuousOn a (spectrum ℝ D) := (Complex.continuous_re.comp_continuousOn hf)
  have hb : ContinuousOn b (spectrum ℝ D) := (Complex.continuous_im.comp_continuousOn hf)
  have hc : ContinuousOn c (spectrum ℝ D) := (Complex.continuous_re.comp_continuousOn hg)
  have he : ContinuousOn e (spectrum ℝ D) := (Complex.continuous_im.comp_continuousOn hg)
  change (cfc a D + Complex.I • cfc b D) * (cfc c D + Complex.I • cfc e D) =
    cfc (fun x => a x * c x - b x * e x) D + Complex.I • cfc (fun x => a x * e x + b x * c x) D
  rw [cfc_sub (fun x => a x * c x) (fun x => b x * e x) D (ha.mul hc) (hb.mul he),
    cfc_add D (fun x => a x * e x) (fun x => b x * c x) (ha.mul he) (hb.mul hc),
    cfc_mul a c D ha hc, cfc_mul b e D hb he, cfc_mul a e D ha he, cfc_mul b c D hb hc,
    add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, Complex.I_mul_I, neg_smul, one_smul, smul_add]
  abel

omit [Nontrivial H] in
theorem phaseCalc_const (z : ℂ) :
    phaseCalc S (fun _ => z) = z • (1 : H →L[ℂ] H) := by
  unfold phaseCalc
  rw [cfc_const _ D (offset_selfadjoint S), cfc_const _ D (offset_selfadjoint S),
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, mul_comm Complex.I,
    ← add_smul, Complex.re_add_im]

theorem phaseCalc_four :
    phaseCalc S (fun d => (↑(arcF d^4) : ℂ)) = F^4 := by
  rw [← phaseRegularized_zero S]
  simp [phaseRegularized, phaseCalc, arcPhase]

omit [Nontrivial H] in
theorem phaseCalc_bound (f : ℝ → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ d ∈ spectrum ℝ D, ‖f d‖ ≤ B) : ‖phaseCalc S f‖ ≤ 2 * B := by
  unfold phaseCalc
  rw [two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_cfc_le hb (fun d hd => (Complex.abs_re_le_norm _).trans (h d hd))
  · rw [norm_smul, Complex.norm_I, one_mul]
    exact norm_cfc_le hb (fun d hd => (Complex.abs_im_le_norm _).trans (h d hd))
omit [Nontrivial H] in
theorem phaseCalc_sub_on {f g : ℝ → ℂ} (hf : ContinuousOn f (spectrum ℝ D))
    (hg : ContinuousOn g (spectrum ℝ D)) :
    phaseCalc S f - phaseCalc S g = phaseCalc S (fun d => f d - g d) := by
  simp only [phaseCalc, Complex.sub_re, Complex.sub_im]
  rw [cfc_sub (fun d => (f d).re) (fun d => (g d).re) D
      (Complex.continuous_re.comp_continuousOn hf) (Complex.continuous_re.comp_continuousOn hg),
    cfc_sub (fun d => (f d).im) (fun d => (g d).im) D
      (Complex.continuous_im.comp_continuousOn hf) (Complex.continuous_im.comp_continuousOn hg),
    smul_sub]
  abel

theorem phaseMean_cont (r : ℝ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    ContinuousOn (phaseMean r n s) (spectrum ℝ D) := by
  have ha := (weightedIntegral S r Complex.reCLM n hs hs').1
  have hb := (weightedIntegral S r Complex.imCLM n hs hs').1
  have h := (Complex.continuous_ofReal.comp_continuousOn ha).add
    ((Complex.continuous_ofReal.comp_continuousOn hb).mul (continuousOn_const (c := Complex.I)))
  exact h.congr (fun x _ => (Complex.re_add_im _).symm)

theorem phaseMean_op_bound (r : ℝ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    ‖phaseCalc S (phaseMean r n s)‖ ≤ 2 * Real.pi :=
  phaseCalc_bound S _ Real.pi_pos.le fun _ hd => phaseMean_bound r n (arcSpec S hd) hs hs'
end
end Entropy
