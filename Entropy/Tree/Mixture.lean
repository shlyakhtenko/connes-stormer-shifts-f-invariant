import Entropy.Tree.ConeDrift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace Entropy
open MeasureTheory Filter
noncomputable section
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p q : Ω → Measure X}
    (hp : Measurable p) (hq : Measurable q)
    (hp' : ∀ᵐ w ∂μ, IsProbabilityMeasure (p w))
    (hq' : ∀ᵐ w ∂μ, IsProbabilityMeasure (q w))

omit [Countable X] [MeasurableSingletonClass X] in
theorem mixture_probability (h : Measurable p) (h' : ∀ᵐ w ∂μ, IsProbabilityMeasure (p w)) :
    IsProbabilityMeasure (μ.bind p) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ h.aemeasurable]
  have e : (fun w => p w Set.univ) =ᵐ[μ] fun _ => 1 := by
    filter_upwards [h'] with w hw
    exact hw.measure_univ
  rw [lintegral_congr_ae e]
  simp

omit [IsProbabilityMeasure μ] in
include hp hp' in
theorem mixture_real (A : Set X) :
    (μ.bind p).real A = ∫ w, (p w).real A ∂μ := by
  have hm := A.to_countable.measurableSet
  rw [measureReal_def,Measure.bind_apply hm hp.aemeasurable]
  symm
  apply integral_toReal ((Measure.measurable_coe hm).comp hp).aemeasurable
  filter_upwards [hp'] with w hw
  exact measure_lt_top _ _

include hp hp' in
theorem kernel_mass_integrable (A : Set X) : Integrable (fun w => (p w).real A) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
  · exact ((Measure.measurable_coe A.to_countable.measurableSet).comp hp).ennreal_toReal.aestronglyMeasurable
  filter_upwards [hp'] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ

theorem variation_le_two (ρ τ : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] :
    discreteVariation ρ τ ≤ 2 := by
  have h := (point_mass_sum ρ).add (point_mass_sum τ)
  have k := ((point_mass_sum ρ).sub (point_mass_sum τ)).summable.abs
  refine (Summable.tsum_le_tsum ?_ k h.summable).trans_eq ?_
  · intro i
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg measureReal_nonneg,abs_of_nonneg measureReal_nonneg])
  · rw [h.tsum_eq,probReal_univ,probReal_univ]; norm_num

include hp hq in
theorem measurable_variation :
    Measurable (fun w => discreteVariation (p w) (q w)) := by
  apply Measurable.tsum
  intro i
  exact (((Measure.measurable_coe (measurableSet_singleton i)).comp hp).ennreal_toReal.sub
    ((Measure.measurable_coe (measurableSet_singleton i)).comp hq).ennreal_toReal).norm

include hp hp' hq hq' in
theorem mixture_variation :
    discreteVariation (μ.bind p) (μ.bind q) ≤ ∫ w, discreteVariation (p w) (q w) ∂μ := by
  apply Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
  intro s
  have h (i : X) : Integrable (fun w => (p w).real {i} - (q w).real {i}) μ := (kernel_mass_integrable μ hp hp' {i}).sub (kernel_mass_integrable μ hq hq' {i})
  calc
    _ ≤ ∑ i ∈ s, ∫ w, |(p w).real {i} - (q w).real {i}| ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      rw [mixture_real μ hp hp',mixture_real μ hq hq',
        ← integral_sub (kernel_mass_integrable μ hp hp' _) (kernel_mass_integrable μ hq hq' _)]
      exact abs_integral_le_integral_abs
    _ ≤ _ := by
      rw [← integral_finsetSum s (fun i _ => (h i).abs)]
      refine integral_mono_ae (integrable_finsetSum s (fun i _ => (h i).abs)) ?_ ?_
      · apply Integrable.mono' (integrable_const (2 : ℝ)) (measurable_variation hp hq).aestronglyMeasurable
        filter_upwards [hp',hq'] with w hw kw
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ discreteVariation (p w) (q w) from
          tsum_nonneg fun _ => abs_nonneg _)]
        exact variation_le_two _ _
      · filter_upwards [hp',hq'] with w hw kw
        exact Summable.sum_le_tsum s (fun i _ => abs_nonneg _)
          ((point_mass_sum (p w)).sub (point_mass_sum (q w))).summable.abs

theorem average_variation_zero (P Q : ℕ → Ω → Measure X)
    (hP : ∀ n, Measurable (P n)) (hQ : ∀ n, Measurable (Q n))
    (hp₁ : ∀ n, ∀ᵐ w ∂μ, IsProbabilityMeasure (P n w))
    (hq₁ : ∀ n, ∀ᵐ w ∂μ, IsProbabilityMeasure (Q n w))
    (h : ∀ᵐ w ∂μ, Tendsto (fun n => discreteVariation (P n w) (Q n w)) atTop (nhds 0)) :
    Tendsto (fun n => discreteVariation (μ.bind (P n)) (μ.bind (Q n))) atTop (nhds 0) := by
  have k := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n w => discreteVariation (P n w) (Q n w)) (f := fun _ => (0 : ℝ))
    (fun _ => 2) (fun n => (measurable_variation (hP n) (hQ n)).aestronglyMeasurable)
    (integrable_const _) (by
      intro n
      filter_upwards [hp₁ n,hq₁ n] with w hw kw
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ discreteVariation (P n w) (Q n w) from
        tsum_nonneg fun _ => abs_nonneg _)]
      exact variation_le_two _ _) h
  rw [integral_zero] at k
  exact squeeze_zero (fun _ => tsum_nonneg fun _ => abs_nonneg _)
    (fun n => mixture_variation μ (hP n) (hQ n) (hp₁ n) (hq₁ n)) k

theorem average_reroot (P : ℕ → Ω → Measure X)
    (hP : ∀ n, Measurable (P n)) (hp₁ : ∀ n, ∀ᵐ w ∂μ, IsProbabilityMeasure (P n w))
    (f : X → X) (r : Ω → Ω) (hr : MeasurePreserving r μ μ)
    (h : ∀ᵐ w ∂μ, Tendsto (fun n => discreteVariation ((P n w).map f) (P n (r w))) atTop (nhds 0)) :
    Tendsto (fun n => discreteVariation ((μ.bind (P n)).map f) (μ.bind (P n))) atTop (nhds 0) := by
  have hf : Measurable f := measurable_of_countable _
  have k := average_variation_zero μ (fun n w => (P n w).map f) (fun n w => P n (r w))
    (fun n => (Measure.measurable_map _ hf).comp (hP n)) (fun n => (hP n).comp hr.measurable)
    (by
      intro n
      filter_upwards [hp₁ n] with w hw
      exact Measure.isProbabilityMeasure_map hf.aemeasurable)
    (fun n => hr.quasiMeasurePreserving.ae (hp₁ n)) h
  apply k.congr
  intro n
  have e : μ.bind (fun w => (P n w).map f) = (μ.bind (P n)).map f := by
    rw [Measure.bind,Measure.bind,← Measure.join_map_map hf,
      Measure.map_map (Measure.measurable_map _ hf) (hP n)]
    rfl
  have e' : μ.bind (fun w => P n (r w)) = μ.bind (P n) := by
    change μ.bind (P n ∘ r) = _
    rw [Measure.bind,← Measure.map_map (hP n) hr.measurable,hr.map_eq]
    rfl
  rw [e,e']

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo]

theorem reroot_reiter (r : GaboriauLyonsInput G) (P : ℕ → (RankTwo → G) → Measure RankTwo)
    (hP : ∀ n, Measurable (P n))
    (hp₁ : ∀ n, ∀ᵐ w ∂r.law, IsProbabilityMeasure (P n w))
    (h : ∀ s, ∀ᵐ w ∂r.law, Tendsto (fun n =>
      discreteVariation ((P n w).map (fun x => s⁻¹*x)) (P n (rerootMap s w))) atTop (nhds 0)) :
    (∀ n, IsProbabilityMeasure (r.law.bind (P n))) ∧
    ∀ s : RankTwo, Tendsto (fun n => discreteVariation
      ((r.law.bind (P n)).map (fun x => s⁻¹*x)) (r.law.bind (P n))) atTop (nhds 0) := by
  letI := r.probability
  exact ⟨fun n => mixture_probability r.law (hP n) (hp₁ n),
    fun s => average_reroot r.law P hP hp₁ _ _ (reroot_preserving r s) (h s)⟩

theorem reroot_obstruction (r : GaboriauLyonsInput G) (P : ℕ → (RankTwo → G) → Measure RankTwo)
    (hP : ∀ n, Measurable (P n))
    (hp₁ : ∀ n, ∀ᵐ w ∂r.law, IsProbabilityMeasure (P n w))
    (h : ∀ s, ∀ᵐ w ∂r.law, Tendsto (fun n =>
      discreteVariation ((P n w).map (fun x => s⁻¹*x)) (P n (rerootMap s w))) atTop (nhds 0)) :
    False := by
  obtain ⟨hμ,hv⟩ := reroot_reiter r P hP hp₁ h
  exact no_rank_two_reiter (fun n => r.law.bind (P n)) hv

end
end Entropy
