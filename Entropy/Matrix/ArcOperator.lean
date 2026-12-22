import Entropy.Matrix.ArcStrong
import Entropy.Matrix.ArcGenerating

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S



def arcCoef (n : ℕ) (d : ℝ) := arcMoment n * (arcF d * d^n * arcF d^4)
theorem arcCoefCont (n : ℕ) : Continuous (arcCoef n) := by
  unfold arcCoef arcF
  fun_prop

theorem arcCoefOp (n : ℕ) : cfc (arcCoef n) D = arcMoment n • (F * D^n * F^4) := by
  have ha := offset_selfadjoint S
  have h := arcF_cont.continuousOn (s := spectrum ℝ D)
  unfold arcCoef
  rw [cfc_const_mul _ (fun d => arcF d * d^n * arcF d^4) D
        (by unfold arcF; fun_prop),
    cfc_mul (fun d => arcF d * d^n) (fun d => arcF d^4) D (by unfold arcF; fun_prop) (h.pow 4),
    cfc_mul arcF (fun d => d^n) D h (by fun_prop), cfc_pow arcF 4 D h ha,
    cfc_pow (fun d => d) n D, arcAbsolute]
  change arcMoment n • (F * cfc (id : ℝ → ℝ) D ^ n * F^4) = _
  rw [cfc_id ℝ D ha]

theorem arcOpGenerating :
    HasSum (fun n : ℕ => arcMoment n • (F * D^n * F^4)) (Real.pi • (F^4)) := by
  have ha := offset_selfadjoint S
  let f : ℕ → C(spectrum ℝ D, ℝ) := fun n =>
    ⟨(spectrum ℝ D).restrict (arcCoef n), (arcCoefCont n).continuousOn.restrict⟩
  have he (n : ℕ) : cfcHom ha (f n) = arcMoment n • (F * D^n * F^4) := by
    rw [← arcCoefOp, cfc_apply _ D ha (arcCoefCont n).continuousOn]
  have hs : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hsum : Summable f := by
    apply Summable.of_norm_bounded (((hs.mul_left 16).mul_left ‖F‖).mul_left Real.pi)
    intro n
    rw [← norm_cfcHom D _ ha, he, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (arcMomentBound n)
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (offset_four_bound S n) (norm_nonneg _)))
      (norm_nonneg _) Real.pi_pos.le
  let g : C(spectrum ℝ D, ℝ) := ⟨(spectrum ℝ D).restrict (fun d => Real.pi * arcF d^4),
    (show Continuous (fun d => Real.pi * arcF d^4) by unfold arcF; fun_prop).continuousOn.restrict⟩
  have ht : HasSum f g := by
    convert hsum.hasSum using 1
    ext x
    rw [← ContinuousMap.tsum_apply hsum]
    exact (arcGeneratingClosed (arcSpec S x.property)).tsum_eq.symm
  have hg : cfcHom ha g = Real.pi • (F^4) := by
    change cfcHom ha g = _
    have hh : cfc (fun d => Real.pi * arcF d^4) D = Real.pi • (F^4) := by
      rw [cfc_const_mul _ _ D (by unfold arcF; fun_prop),
        cfc_pow arcF 4 D arcF_cont.continuousOn ha, arcAbsolute]
    rw [cfc_apply _ D ha (by unfold arcF; fun_prop)] at hh
    exact hh
  rw [← hg]
  exact (ht.map (cfcHom ha) (isometry_cfcHom (R := ℝ) D ha).continuous).congr_fun (fun n => (he n).symm)

end
end Entropy
