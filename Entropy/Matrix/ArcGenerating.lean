import Entropy.Matrix.ArcLimit
namespace Entropy
noncomputable section
open Set MeasureTheory Filter Topology Polynomial.Chebyshev
set_option maxHeartbeats 800000
variable {d t s a b : ℝ}

theorem arcResolvent (hd : |d| < 1) :
    (∫ t in (-1:ℝ)..1, arcKernel 0 t d) = Real.pi := by
  have hc : ContinuousOn (fun t => arcF d / (1+t*d)) (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    refine continuousOn_const.div (by fun_prop) ?_
    intro t ht
    rw [mul_comm]
    exact (arcDen_pos (abs_le.mpr ht) hd).ne'
  have hi : IntervalIntegrable (fun t => arcKernel 0 t d) volume (-1) 1 := by
    simpa [arcKernel] using arcInt.continuousOn_mul hc
  have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hu : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hg : ∀ᶠ s in 𝓝[<] (1:ℝ), s ∈ uIcc (-1:ℝ) 1 ∧ -s ∈ uIcc (-1:ℝ) 1 := by
    filter_upwards [hu.eventually (le_mem_nhds zero_lt_one), self_mem_nhdsWithin] with s h k
    change s < 1 at k
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    simp only [mem_Icc]; constructor <;> constructor <;> linarith
  have hh := ((hp 1 right_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu,hg.mono fun _ h => h.1⟩)).sub
    ((hp _ left_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu.neg,hg.mono fun _ h => h.2⟩))
  simp only [Function.comp_def, intervalIntegral.integral_same, sub_zero] at hh
  have hm := arcInteriorLimit 0 hd (show Tendsto id (𝓝[<] (1:ℝ)) (𝓝[<] 1) from tendsto_id) (tendsto_const_nhds (x := d))
  simp only [arcMoment, arcDensity, pow_zero, one_mul, arcMass] at hm
  refine tendsto_nhds_unique (hh.congr' ?_) hm
  filter_upwards [hg] with s h
  exact intervalIntegral.integral_interval_sub_left
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc h.1))
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc h.2))

theorem arcGenerating (hd : |d| < 1) :
    HasSum (fun n : ℕ => arcF d * d^n * arcMoment n) Real.pi := by
  have ht : ∀ᵐ t ∂measureT, |t| ≤ 1 :=
    (ae_restrict_mem (μ := volume.withDensity _) measurableSet_Ioc).mono
      fun _ h => abs_le.mpr ⟨h.1.le,h.2⟩
  have hf : 0 ≤ arcF d := Real.sqrt_nonneg _
  have h := hasSum_integral_of_dominated_convergence
    (μ := measureT) (F := fun (n : ℕ) (t : ℝ) => arcF d * d^n * t^n)
    (f := fun t => arcF d / (1 + t * -d))
    (fun n _ => arcF d * |d|^n)
    (fun n => Continuous.aestronglyMeasurable (by fun_prop))
    (by
      intro n
      filter_upwards [ht] with t h
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf, abs_pow, abs_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) h))
    (Eventually.of_forall fun _ =>
      (summable_geometric_of_lt_one (abs_nonneg _) hd).mul_left _)
    (integrable_measureT continuousOn_const)
    (by
      filter_upwards [ht] with t h
      have h' : ‖d*t‖ < 1 := by
        rw [Real.norm_eq_abs, abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h) hd
      simpa only [mul_pow, ← mul_assoc, div_eq_mul_inv, show 1+t * -d = 1-d*t by ring]
        using (hasSum_geometric_of_norm_lt_one h').mul_left (arcF d))
  have he : (∫ t, arcF d / (1 + t * -d) ∂measureT) = Real.pi := by
    rw [integral_measureT]
    simpa [arcKernel, arcF, Real.sqrt_inv] using arcResolvent (d := -d) (by rwa [abs_neg])
  rw [he] at h
  refine h.congr_fun ?_
  intro n
  rw [integral_const_mul, integral_measureT]
  simp [arcMoment,arcDensity,arcF,Real.sqrt_inv]

theorem arcGeneratingClosed (hd : |d| ≤ 1) :
    HasSum (fun n : ℕ => arcMoment n * (arcF d * d^n * arcF d^4)) (Real.pi * arcF d^4) := by
  rcases hd.eq_or_lt with he|he
  · have hz : arcF d = 0 := by unfold arcF; rw [← sq_abs d, he]; simp
    simp [hz]
  exact ((arcGenerating he).mul_right (arcF d^4)).congr_fun (by intro n; ring)

end
end Entropy
