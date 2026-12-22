import Entropy.Matrix.ArcPhaseLimit
namespace Entropy
noncomputable section
open Set MeasureTheory Filter Topology Polynomial.Chebyshev
set_option maxHeartbeats 800000
variable {d t s a b : ℝ}

theorem phaseBound (r : ℝ) (n : ℕ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ‖∫ x in a..b, phaseDensity r n x‖ ≤ Real.pi := by
  have hi := arcInt.mono_set (c := a) (d := b) (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb)
  rw [← arcMass]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le hab ?_ hi)
    (intervalIntegral.integral_mono_interval ha hab hb
      (Eventually.of_forall fun x => inv_nonneg.mpr (Real.sqrt_nonneg _)) arcInt)
  refine Eventually.of_forall fun x hx => ?_
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  rw [phaseDensity, norm_mul, arcPhase_norm, one_mul, Complex.norm_real, arcDensity, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg
    (show 0 ≤ (arcF x)⁻¹ from inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (pow_le_one₀ (abs_nonneg _) hx')

theorem phaseMean_bound (r : ℝ) (n : ℕ) (hd : |d| ≤ 1) (hs : 0 ≤ s) (hs' : s < 1) :
    ‖phaseMean r n s d‖ ≤ Real.pi := by
  rcases hd.eq_or_lt with he|he
  · have hz : arcF d = 0 := by unfold arcF; rw [← sq_abs d, he]; simp
    simpa [phaseMean, arcKernel, hz] using Real.pi_pos.le
  have ht : |-s| < 1 := by rwa [abs_neg, abs_of_nonneg hs]
  have hu : |s| < 1 := by rwa [abs_of_nonneg hs]
  rw [phaseSub r n he hs hs', norm_mul, arcPhase_norm, one_mul]
  refine phaseBound r n (abs_lt.mp (arcK_lt he ht)).1.le ?_ (abs_lt.mp (arcK_lt he hu)).2.le
  unfold arcK
  rw [div_le_div_iff₀ (arcDen_pos he.le ht) (arcDen_pos he.le hu)]
  nlinarith [mul_nonneg hs (arcSq_pos he).le]
variable {ι : Type*} {l : Filter ι} {u v : ι → ℝ}

theorem phaseJoint (r : ℝ) (n : ℕ) (hd : d ∈ Icc (-1:ℝ) 1)
    (hu : Tendsto u l (𝓝[<] 1)) (hv : Tendsto v l (𝓝[Icc (-1:ℝ) 1] d)) :
    Tendsto (fun i => (arcF (v i) : ℂ) * (phaseMean r n (u i) (v i) - arcPhase r (-(v i)) * phaseMoment r n)) l (𝓝 0) := by
  have hv' := hv.mono_right nhdsWithin_le_nhds
  have hf : Tendsto (fun i => arcF (v i)) l (𝓝 (arcF d)) :=
    (show Continuous arcF by unfold arcF; fun_prop).continuousAt.tendsto.comp hv'
  rcases (abs_le.mpr hd).eq_or_lt with he|he
  · have hz : arcF d = 0 := by unfold arcF; rw [← sq_abs d, he]; simp
    rw [hz] at hf
    refine hf.ofReal.zero_mul_isBoundedUnder_le ⟨Real.pi + ‖phaseMoment r n‖, ?_⟩
    change ∀ᶠ i in l, ‖phaseMean r n (u i) (v i) - arcPhase r (-(v i)) * phaseMoment r n‖ ≤ Real.pi + ‖phaseMoment r n‖
    have hu' := hu.mono_right nhdsWithin_le_nhds
    filter_upwards [hu'.eventually (le_mem_nhds zero_lt_one), hu.eventually self_mem_nhdsWithin,
      hv.eventually self_mem_nhdsWithin] with i hi hj hk
    refine (norm_sub_le _ _).trans (add_le_add (phaseMean_bound r n (abs_le.mpr hk) hi hj) ?_)
    rw [norm_mul, arcPhase_norm, one_mul]
  · have ha : 1 + -d ≠ 0 := by linarith [(abs_lt.mp he).2]
    have hb : 1 - -d ≠ 0 := by linarith [(abs_lt.mp he).1]
    have hp : Tendsto (fun i => arcPhase r (-v i)) l (𝓝 (arcPhase r (-d))) :=
      (show ContinuousAt (arcPhase r) (-d) by
        unfold arcPhase arcLog
        fun_prop (disch := assumption)).tendsto.comp hv'.neg
    simpa only [sub_self, mul_zero] using
      hf.ofReal.mul ((phaseInteriorLimit r n he hu hv').sub (hp.mul_const (phaseMoment r n)))

theorem phaseUniform (r : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[<] (1:ℝ), ∀ d ∈ Icc (-1:ℝ) 1,
      ‖(arcF d : ℂ) * (phaseMean r n s d - arcPhase r (-d) * phaseMoment r n)‖ < ε := by
  refine (isCompact_Icc (a := (-1:ℝ)) (b := 1)).induction_on
    (p := fun K => ∀ᶠ s in 𝓝[<] (1:ℝ), ∀ d ∈ K,
      ‖(arcF d : ℂ) * (phaseMean r n s d - arcPhase r (-d) * phaseMoment r n)‖ < ε) (by simp) ?_ ?_ ?_
  · exact fun _ _ h ht => ht.mono fun _ hh d hd => hh d (h hd)
  · intro A B ha hb
    filter_upwards [ha,hb] with s h k
    exact fun d hd => hd.elim (h d) (k d)
  · intro x hx
    have hh := (phaseJoint (u := @Prod.fst ℝ ℝ) (v := @Prod.snd ℝ ℝ) r n hx tendsto_fst tendsto_snd).eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hh
    refine ⟨V,hV,?_⟩
    filter_upwards [hU] with s hs d hd
    have hy := hUV (show (s,d) ∈ U ×ˢ V from ⟨hs,hd⟩)
    simpa only [Metric.mem_ball, dist_zero_right] using hy

end
end Entropy
