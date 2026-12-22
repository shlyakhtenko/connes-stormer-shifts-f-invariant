import Entropy.Tree.Strip
import Entropy.Tree.Mixture
import Mathlib.Probability.UniformOn

namespace Entropy
open MeasureTheory ProbabilityTheory
noncomputable section
variable [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo]

theorem measurable_uniform_indices :
    Measurable (uniformOn : Set RankTwo → Measure RankTwo) := by
  apply (measurable_const (a := (0 : Measure RankTwo))).measurable_of_countable_ne
  apply Set.Countable.setOf_finite.mono
  intro A h
  by_contra hi
  exact h (uniformOn_eq_zero.mpr (Or.inl hi)).symm

theorem uniform_translate (s : RankTwo) (A : Set RankTwo) :
    (uniformOn A).map (fun t => s⁻¹*t) = uniformOn ((fun t => s*t) ⁻¹' A) := by
  have hm (B : Set RankTwo) := B.to_countable.measurableSet
  have h (B : Set RankTwo) : Measure.count ((fun t => s*t) ⁻¹' B) = Measure.count B := by
    rw [Measure.count_apply (hm _),Measure.count_apply (hm _),
      Set.encard_preimage_of_bijective (f := fun t => s*t) (Equiv.mulLeft s).bijective]
  ext B hb
  rw [Measure.map_apply (measurable_of_countable _) hb,uniformOn,uniformOn,
    cond_apply (hm A),cond_apply (hm _),h]
  have e : (fun t => s*t) ⁻¹' (A ∩ (fun t => s⁻¹*t) ⁻¹' B) =
      ((fun t => s*t) ⁻¹' A) ∩ B := by ext t; simp
  rw [← e,h]

variable {G : Type} [Group G] (f : ℕ → G)

def stripLaw (n : ℕ) (i : RankTwo → G) (S : Set G) :=
  uniformOn (firstStrip f i S n)

theorem strip_probability (n : ℕ) (i : RankTwo → G) (S : Set G)
    (hi : i 1 = 1) (hinj : Function.Injective i) (hf : Function.Surjective f)
    (hs : ∀ k, (S ∩ enlargement f i k).Finite) (hS : S.Infinite) :
    IsProbabilityMeasure (stripLaw f n i S) := by
  obtain ⟨h,h'⟩ := first_strip_finite f i S hi hinj hf hs hS n
  exact isProbabilityMeasure_uniformOn h h'

theorem strip_translate (s : RankTwo) (n : ℕ) (i : RankTwo → G) (S : Set G) :
    (stripLaw f n i S).map (fun t => s⁻¹*t) =
      stripLaw f n (rerootMap s i) (rerootSet i S s) := by
  rw [stripLaw,stripLaw,uniform_translate,first_strip_reroot]

theorem strip_measurable [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] (n : ℕ) :
    Measurable (fun w : (RankTwo → G) × Set G => stripLaw f n w.1 w.2) :=
  measurable_uniform_indices.comp (measurable_first_strip f n)

end
end Entropy
