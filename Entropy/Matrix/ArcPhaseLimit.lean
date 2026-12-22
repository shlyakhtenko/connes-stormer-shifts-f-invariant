import Entropy.Matrix.ArcPhase
namespace Entropy
noncomputable section
open Set MeasureTheory Filter Topology Polynomial.Chebyshev
set_option maxHeartbeats 800000
variable {d t s a b : ℝ}

variable {ι : Type*} {l : Filter ι} {u v : ι → ℝ}

theorem phaseInteriorLimit (r : ℝ) (n : ℕ) (hd : |d| < 1)
    (hu : Tendsto u l (𝓝[<] 1)) (hv : Tendsto v l (𝓝 d)) :
    Tendsto (fun i => phaseMean r n (u i) (v i)) l (𝓝 (arcPhase r (-d) * phaseMoment r n)) := by
  have hu' : Tendsto u l (𝓝 1) := hu.mono_right nhdsWithin_le_nhds
  have good : ∀ᶠ i in l, 0 ≤ u i ∧ u i < 1 ∧ |v i| < 1 :=
    ((hu'.eventually (le_mem_nhds zero_lt_one)).and
      ((hu.eventually self_mem_nhdsWithin).and (hv.abs.eventually (gt_mem_nhds hd))))
  have hp : Tendsto (fun i => arcK (v i) (u i)) l (𝓝 1) := by
    have h : 0 < 1 + 1*d := by linarith [(abs_lt.mp hd).1]
    have hh := (hv.add hu').div (tendsto_const_nhds (x := (1:ℝ)) |>.add (hu'.mul hv)) h.ne'
    rwa [show (d+1)/(1+1*d) = 1 by rw [add_comm d, one_mul, div_self (by linarith)]] at hh
  have hm : Tendsto (fun i => arcK (v i) (-u i)) l (𝓝 (-1)) := by
    have h : 0 < 1 + -1*d := by linarith [(abs_lt.mp hd).2]
    have hh := (hv.add hu'.neg).div (tendsto_const_nhds (x := (1:ℝ)) |>.add (hu'.neg.mul hv)) h.ne'
    rw [show (d+ -1)/(1+ -1*d) = -1 by rw [div_eq_iff h.ne']; ring] at hh
    exact hh
  have mem : ∀ᶠ i in l, arcK (v i) (u i) ∈ uIcc (-1:ℝ) 1 ∧
      arcK (v i) (-u i) ∈ uIcc (-1:ℝ) 1 := by
    filter_upwards [good] with i hi
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact ⟨abs_le.mp (arcK_lt hi.2.2 (by rw [abs_of_nonneg hi.1]; exact hi.2.1)).le,
      abs_le.mp (arcK_lt hi.2.2 (by rw [abs_neg, abs_of_nonneg hi.1]; exact hi.2.1)).le⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' (phaseDensityInt r n) left_mem_uIcc
  have hh := ((hc 1 right_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hp,mem.mono fun _ h => h.1⟩)).sub
    ((hc _ left_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hm,mem.mono fun _ h => h.2⟩))
  simp only [Function.comp_def, intervalIntegral.integral_same, sub_zero] at hh
  have hc' : Tendsto (fun i => arcPhase r (-v i)) l (𝓝 (arcPhase r (-d))) := by
    have ha : 1 + -d ≠ 0 := by linarith [(abs_lt.mp hd).2]
    have hb : 1 - -d ≠ 0 := by linarith [(abs_lt.mp hd).1]
    exact (show ContinuousAt (arcPhase r) (-d) by
      unfold arcPhase arcLog
      fun_prop (disch := assumption)).tendsto.comp hv.neg
  refine (hc'.mul hh).congr' ?_
  filter_upwards [good,mem] with i hi hmem
  rw [phaseSub r n hi.2.2 hi.1 hi.2.1]
  congr 1
  exact intervalIntegral.integral_interval_sub_left
    ((phaseDensityInt r n).mono_set (uIcc_subset_uIcc left_mem_uIcc hmem.1))
    ((phaseDensityInt r n).mono_set (uIcc_subset_uIcc left_mem_uIcc hmem.2))

theorem phaseResolvent (r : ℝ) (hd : |d| < 1) :
    (∫ t in (-1:ℝ)..1, arcPhase r t * (arcKernel 0 t d : ℂ)) = arcPhase r (-d) * phaseMoment r 0 := by
  have hc : ContinuousOn (fun t => arcF d / (1+t*d)) (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    refine continuousOn_const.div (by fun_prop) ?_
    intro t ht
    rw [mul_comm]
    exact (arcDen_pos (abs_le.mpr ht) hd).ne'
  have hi : IntervalIntegrable (fun t => arcKernel 0 t d) volume (-1) 1 := by
    simpa [arcKernel] using arcInt.continuousOn_mul hc
  have hi' : IntervalIntegrable (fun t => arcPhase r t * (arcKernel 0 t d : ℂ)) volume (-1) 1 := by
    rw [intervalIntegrable_iff]
    apply (intervalIntegrable_iff.mp hi).norm.mono'
    · unfold arcPhase arcLog arcKernel arcK arcF
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards with t
      simp [arcPhase_norm]
  have hp := intervalIntegral.continuousOn_primitive_interval' hi' left_mem_uIcc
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
  have hm := phaseInteriorLimit r 0 hd (show Tendsto id (𝓝[<] (1:ℝ)) (𝓝[<] 1) from tendsto_id) (tendsto_const_nhds (x := d))
  refine tendsto_nhds_unique (hh.congr' ?_) hm
  filter_upwards [hg] with s h
  exact intervalIntegral.integral_interval_sub_left
    (hi'.mono_set (uIcc_subset_uIcc left_mem_uIcc h.1))
    (hi'.mono_set (uIcc_subset_uIcc left_mem_uIcc h.2))

theorem phaseMoment_continuous (n : ℕ) : Continuous (fun r => phaseMoment r n) := by
  apply intervalIntegral.continuous_of_dominated_interval
    (F := fun r => phaseDensity r n) (bound := fun t => ‖arcDensity n t‖)
  · exact fun r => (intervalIntegrable_iff.mp (phaseDensityInt r n)).aestronglyMeasurable
  · intro r
    filter_upwards with t
    simp [phaseDensity, arcPhase_norm]
  · exact (arcDensityInt n).norm
  · filter_upwards with t
    intro _
    unfold phaseDensity arcPhase
    fun_prop

theorem phaseMoment_near_zero : ∀ᶠ r : ℝ in 𝓝 0, phaseMoment r 0 ≠ 0 := by
  have hz : phaseMoment 0 0 = (Real.pi : ℂ) := by
    simp only [phaseMoment, phaseDensity, arcPhase, arcDensity, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, one_mul, pow_zero, intervalIntegral.integral_ofReal, arcMass]
  exact (phaseMoment_continuous 0).continuousAt.eventually_ne
    (by rw [hz]; exact_mod_cast Real.pi_ne_zero)

end
end Entropy
