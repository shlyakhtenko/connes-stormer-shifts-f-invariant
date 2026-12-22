import Entropy.Matrix.ArcPhaseCalc

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S

theorem phaseRangeLimit (r : ℝ) (n : ℕ) : Tendsto
    (fun s => phaseCalc S (phaseMean r n s) * F^4) (𝓝[<] 1)
    (𝓝 (phaseMoment r n • phaseRegularized S (-r))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [arcGood, phaseUniform r n (show 0 < ε/4 by positivity)] with s hs he
  rw [dist_eq_norm]
  let f := phaseMean r n s
  let g := fun d => (↑(arcF d^4) : ℂ)
  let p := fun d => arcPhase (-r) d * g d
  let z := phaseMoment r n
  have hf := phaseMean_cont S r n hs.1 hs.2
  have hg : ContinuousOn g (spectrum ℝ D) :=
    (Complex.continuous_ofReal.comp (arcF_cont.pow 4)).continuousOn
  have hp : ContinuousOn p (spectrum ℝ D) := (phaseDamped_cont (-r)).continuousOn
  have hz : ContinuousOn (fun _ => z) (spectrum ℝ D) := continuousOn_const
  have h : phaseCalc S (fun _ => z) * phaseCalc S p = z • phaseRegularized S (-r) := by
    rw [phaseCalc_const, smul_mul_assoc, one_mul]
    rfl
  change ‖phaseCalc S f * F^4 - z • phaseRegularized S (-r)‖ < ε
  rw [← h, ← phaseCalc_four, phaseCalc_mul_on S hf hg, phaseCalc_mul_on S hz hp,
    phaseCalc_sub_on S (f := fun d => phaseMean r n s d * g d) (g := fun d => z * p d) (hf.mul hg) (hz.mul hp)]
  refine lt_of_le_of_lt (phaseCalc_bound S _ (show 0 ≤ ε/4 by positivity) ?_) (by linarith)
  intro d hd
  have hn : arcPhase (-r) d = arcPhase r (-d) := by
    have hl : arcLog (-d) = -arcLog d := by simp [arcLog, sub_eq_add_neg, add_comm]
    simp [arcPhase, hl]
  have hb : ‖(arcF d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, arcF, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg d])
  have eq : f d * g d - z * p d =
      (arcF d : ℂ) * (phaseMean r n s d - arcPhase r (-d) * phaseMoment r n) *
        (arcF d : ℂ)^3 := by
    unfold f p z g
    rw [hn, Complex.ofReal_pow]
    ring
  rw [eq, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)).trans
    (he d (abs_le.mp (arcSpec S hd))).le
theorem phaseStrong (r : ℝ) (n : ℕ) (v : H) :
    Tendsto (fun s => phaseCalc S (phaseMean r n s) v) (𝓝[<] 1)
      (𝓝 (phaseMoment r n • modularPhase S (-r) v)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hy⟩ := (dense_offset_test S).exists_dist_lt v
    (show 0 < ε / (6 * Real.pi) by positivity)
  have ht := (ContinuousLinearMap.apply ℂ H y).continuous.continuousAt.tendsto.comp
    (phaseRangeLimit S r n)
  change Tendsto (fun s => phaseCalc S (phaseMean r n s) ((F^4) y)) _
    (𝓝 (phaseMoment r n • phaseRegularized S (-r) y)) at ht
  rw [← modularPhase_apply] at ht
  filter_upwards [arcGood, Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with s hs h
  let A := phaseCalc S (phaseMean r n s)
  let u := (F^4) y
  let B := fun x => phaseMoment r n • modularPhase S (-r) x
  have h₁ : dist (A v) (A u) ≤ 2 * Real.pi * dist v u := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (phaseMean_op_bound S r n hs.1 hs.2) (norm_nonneg _))
  have h₂ : dist (B u) (B v) ≤ Real.pi * dist v u := by
    unfold B
    rw [dist_comm, dist_eq_norm, ← smul_sub, ← map_sub, norm_smul, modularPhase_norm,
      dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (phaseBound r n le_rfl (by norm_num) le_rfl) (norm_nonneg _)
  change dist (A u) (B u) < ε/2 at h
  change dist v u < _ at hy
  exact lt_of_le_of_lt (dist_triangle4 (A v) (A u) (B u) (B v))
    (by linarith [(lt_div_iff₀ (by positivity : 0 < 6 * Real.pi)).mp hy])

end
end Entropy
