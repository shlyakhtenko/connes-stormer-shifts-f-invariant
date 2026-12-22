import Entropy.Tree.UniformStrip
import Mathlib.Probability.Kernel.MeasurableLIntegral

namespace Entropy
open MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 400000
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo]
  (f : ℕ → G) (n : ℕ) (i : RankTwo → G) (ρ : Measure (Set G))

def stripAverage := ρ.bind (stripLaw f n i)

theorem strip_measurable_right : Measurable (stripLaw f n i) := by
  unfold stripLaw
  have hm : Measurable (fun S : Set G => firstStrip f i S n) :=
    (measurable_first_strip f n).comp ((measurable_const (a := i)).prodMk measurable_id)
  exact measurable_uniform_indices.comp hm

theorem strip_average_measurable (κ : Kernel (RankTwo → G) (Set G)) [IsMarkovKernel κ] :
    Measurable (fun w => stripAverage f n w (κ w)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [stripAverage,Measure.bind_apply hA (strip_measurable_right f n _).aemeasurable]
  exact Measurable.lintegral_kernel_prod_right' ((Measure.measurable_coe hA).comp (strip_measurable f n))

theorem strip_average_probability [IsProbabilityMeasure ρ] (hi : i 1 = 1)
    (hinj : Function.Injective i) (hf : Function.Surjective f)
    (h : ∀ᵐ S ∂ρ, S.Infinite ∧ ∀ k, (S ∩ enlargement f i k).Finite) :
    IsProbabilityMeasure (stripAverage f n i ρ) := by
  apply mixture_probability ρ (strip_measurable_right f n i)
  filter_upwards [h] with S hS
  exact strip_probability f n i S hi hinj hf hS.2 hS.1

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo] in
theorem measurable_reroot_set (s : RankTwo) : Measurable (fun S => rerootSet i S s) :=
  measurable_set_iff.mpr fun x => measurable_set_mem (i s*x)

theorem strip_average_covariant (s : RankTwo) :
    (stripAverage f n i ρ).map (fun x => s⁻¹*x) =
      stripAverage f n (rerootMap s i) (ρ.map (fun S => rerootSet i S s)) := by
  let t : RankTwo → RankTwo := fun x => s⁻¹*x
  have ht : Measurable t := measurable_of_countable _
  have e : Measure.map t ∘ stripLaw f n i =
      stripLaw f n (rerootMap s i) ∘ (fun S => rerootSet i S s) :=
    funext (fun S => strip_translate f s n i S)
  change (stripAverage f n i ρ).map t = _
  rw [stripAverage,stripAverage,Measure.bind,Measure.bind,← Measure.join_map_map ht,
    Measure.map_map (Measure.measurable_map t ht) (strip_measurable_right f n i),
    Measure.map_map (strip_measurable_right f n _) (measurable_reroot_set i s),e]

end
end Entropy
