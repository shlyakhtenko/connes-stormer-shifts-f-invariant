import Entropy.Matrix.ArcPhaseNorm

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S



def phaseCalc (f : ℝ → ℂ) :=
  cfc (fun d => (f d).re) D + Complex.I • cfc (fun d => (f d).im) D

omit [Nontrivial H] in
theorem phaseCalc_mul {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    phaseCalc S f * phaseCalc S g = phaseCalc S (fun d => f d * g d) := by
  let a := fun d => (f d).re
  let b := fun d => (f d).im
  let c := fun d => (g d).re
  let e := fun d => (g d).im
  have ha : ContinuousOn a (spectrum ℝ D) := (Complex.continuous_re.comp hf).continuousOn
  have hb : ContinuousOn b (spectrum ℝ D) := (Complex.continuous_im.comp hf).continuousOn
  have hc : ContinuousOn c (spectrum ℝ D) := (Complex.continuous_re.comp hg).continuousOn
  have he : ContinuousOn e (spectrum ℝ D) := (Complex.continuous_im.comp hg).continuousOn
  change (cfc a D + Complex.I • cfc b D) * (cfc c D + Complex.I • cfc e D) =
    cfc (fun x => a x * c x - b x * e x) D + Complex.I • cfc (fun x => a x * e x + b x * c x) D
  rw [cfc_sub (fun x => a x * c x) (fun x => b x * e x) D (ha.mul hc) (hb.mul he),
    cfc_add D (fun x => a x * e x) (fun x => b x * c x) (ha.mul he) (hb.mul hc),
    cfc_mul a c D ha hc, cfc_mul b e D hb he, cfc_mul a e D ha he, cfc_mul b c D hb hc,
    add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, Complex.I_mul_I, neg_smul, one_smul, smul_add]
  abel

theorem phaseRegularized_zero : phaseRegularized S 0 = F^4 := by
  simp only [phaseRegularized, arcPhase, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, one_mul, Complex.ofReal_re, Complex.ofReal_im]
  rw [cfc_pow arcF 4 D arcF_cont.continuousOn (offset_selfadjoint S), arcAbsolute]
  simp

theorem phaseRegularized_mul (r s : ℝ) :
    phaseRegularized S r * phaseRegularized S s = phaseRegularized S (r+s) * F^4 := by
  rw [← phaseRegularized_zero S]
  let f := fun u d => arcPhase u d * ↑(arcF d^4)
  change phaseCalc S (f r) * phaseCalc S (f s) = phaseCalc S (f (r+s)) * phaseCalc S (f 0)
  rw [phaseCalc_mul S (phaseDamped_cont r) (phaseDamped_cont s),
    phaseCalc_mul S (phaseDamped_cont (r+s)) (phaseDamped_cont 0)]
  congr 1
  funext d
  simp only [arcPhase, zero_mul, Complex.ofReal_zero, Complex.exp_zero, add_mul,
    Complex.ofReal_add, Complex.exp_add]
  ring
omit [Nontrivial H] in
theorem phase_cancel {A B : H →L[ℂ] H} (h : A * F^4 = B * F^4) : A = B := by
  exact DFunLike.coe_injective ((dense_offset_test S).equalizer A.continuous
    B.continuous (congrArg DFunLike.coe h))

theorem modularPhase_mul_four (r : ℝ) : modularPhase S r * F^4 = phaseRegularized S r :=
  ContinuousLinearMap.ext (modularPhase_apply S r)

theorem modularPhase_zero : modularPhase S 0 = 1 := by
  apply phase_cancel S
  rw [modularPhase_mul_four, phaseRegularized_zero, one_mul]

theorem modularPhase_add (r s : ℝ) :
    modularPhase S (r+s) = modularPhase S r * modularPhase S s := by
  have h := phaseRegularized_mul S 0 s
  rw [phaseRegularized_zero, zero_add] at h
  apply phase_cancel S
  rw [modularPhase_mul_four, mul_assoc, modularPhase_mul_four]
  apply phase_cancel S
  rw [mul_assoc, ← h, ← mul_assoc, modularPhase_mul_four, phaseRegularized_mul]

theorem modularPhase_inverse (r : ℝ) :
    modularPhase S (-r) * modularPhase S r = 1 ∧
    modularPhase S r * modularPhase S (-r) = 1 := by
  rw [← modularPhase_add, ← modularPhase_add, neg_add_cancel, add_neg_cancel, modularPhase_zero]
  exact ⟨rfl,rfl⟩

end
end Entropy
