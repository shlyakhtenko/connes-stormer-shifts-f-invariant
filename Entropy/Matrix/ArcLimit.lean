import Entropy.Matrix.ArcBound
namespace Entropy
noncomputable section
open Set MeasureTheory Filter Topology Polynomial.Chebyshev
set_option maxHeartbeats 800000
variable {d t s a b : ℝ}

variable {ι : Type*} {l : Filter ι} {u v : ι → ℝ}

theorem arcInteriorLimit (n : ℕ) (hd : |d| < 1)
    (hu : Tendsto u l (𝓝[<] 1)) (hv : Tendsto v l (𝓝 d)) :
    Tendsto (fun i => arcMean n (u i) (v i)) l (𝓝 (arcMoment n)) := by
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
  have hc := intervalIntegral.continuousOn_primitive_interval' (arcDensityInt n) left_mem_uIcc
  have hh := ((hc 1 right_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hp,mem.mono fun _ h => h.1⟩)).sub
    ((hc _ left_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hm,mem.mono fun _ h => h.2⟩))
  simp only [Function.comp_def, intervalIntegral.integral_same, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [good,mem] with i hi hmem
  rw [arcSub n hi.2.2 hi.1 hi.2.1]
  exact intervalIntegral.integral_interval_sub_left
    ((arcDensityInt n).mono_set (uIcc_subset_uIcc left_mem_uIcc hmem.1))
    ((arcDensityInt n).mono_set (uIcc_subset_uIcc left_mem_uIcc hmem.2))

theorem arcJoint (n : ℕ) (hd : d ∈ Icc (-1:ℝ) 1)
    (hu : Tendsto u l (𝓝[<] 1)) (hv : Tendsto v l (𝓝[Icc (-1:ℝ) 1] d)) :
    Tendsto (fun i => arcF (v i) * (arcMean n (u i) (v i) - arcMoment n)) l (𝓝 0) := by
  have hv' := hv.mono_right nhdsWithin_le_nhds
  have hf : Tendsto (fun i => arcF (v i)) l (𝓝 (arcF d)) :=
    (show Continuous arcF by unfold arcF; fun_prop).continuousAt.tendsto.comp hv'
  rcases (abs_le.mpr hd).eq_or_lt with he|he
  · have hz : arcF d = 0 := by unfold arcF; rw [← sq_abs d, he]; simp
    rw [hz] at hf
    refine hf.zero_mul_isBoundedUnder_le ⟨Real.pi + |arcMoment n|, ?_⟩
    change ∀ᶠ i in l, ‖arcMean n (u i) (v i) - arcMoment n‖ ≤ Real.pi + |arcMoment n|
    have hu' := hu.mono_right nhdsWithin_le_nhds
    filter_upwards [hu'.eventually (le_mem_nhds zero_lt_one), hu.eventually self_mem_nhdsWithin,
      hv.eventually self_mem_nhdsWithin] with i hi hj hk
    simp only [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add_left (arcMean_bound n (abs_le.mpr hk) hi hj) _)
  · simpa only [sub_self, mul_zero] using
      hf.mul ((arcInteriorLimit n he hu hv').sub_const (arcMoment n))

theorem arcUniform (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[<] (1:ℝ), ∀ d ∈ Icc (-1:ℝ) 1,
      |arcF d * (arcMean n s d - arcMoment n)| < ε := by
  refine (isCompact_Icc (a := (-1:ℝ)) (b := 1)).induction_on
    (p := fun K => ∀ᶠ s in 𝓝[<] (1:ℝ), ∀ d ∈ K,
      |arcF d * (arcMean n s d - arcMoment n)| < ε) (by simp) ?_ ?_ ?_
  · exact fun _ _ h ht => ht.mono fun _ hh d hd => hh d (h hd)
  · intro A B ha hb
    filter_upwards [ha,hb] with s h k
    exact fun d hd => hd.elim (h d) (k d)
  · intro x hx
    have hh := (arcJoint n hx tendsto_fst tendsto_snd).eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hh
    refine ⟨V,hV,?_⟩
    filter_upwards [hU] with s hs d hd
    have hy : arcF d * (arcMean n s d - arcMoment n) ∈ Metric.ball (0:ℝ) ε :=
      hUV (show (s,d) ∈ U ×ˢ V from ⟨hs,hd⟩)
    simpa [Metric.mem_ball, Real.dist_eq] using hy

end
end Entropy
