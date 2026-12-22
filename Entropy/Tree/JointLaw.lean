import Entropy.Tree.Inclusion
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace Entropy
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
variable {G : Type} [Countable G]

def bitsToSet (b : G → Bool) : Set G := {x | b x = true}

omit [Countable G] in
theorem bits_measurable : Measurable (bitsToSet (G := G)) := by
  apply measurable_set_iff.mpr
  intro x
  apply measurableSet_setOf.mp
  change MeasurableSet ((fun b : G → Bool => b x) ⁻¹' {true})
  exact (measurable_pi_apply x) (measurableSet_singleton true)

omit [Countable G] in
theorem bits_clopen (A : Finset G) : IsClopen (bitsToSet ⁻¹' inclusionEvent A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [inclusionEvent,isClopen_univ]
  | @insert a A _ ih =>
    have e : bitsToSet ⁻¹' inclusionEvent (insert a A) =
        (fun b : G → Bool => b a) ⁻¹' {true} ∩ bitsToSet ⁻¹' inclusionEvent A := by
      ext b
      simp [inclusionEvent,bitsToSet]
    rw [e]
    exact ((isClopen_discrete _).preimage (continuous_apply a)).inter ih

theorem joint_law_exists (p : Finset G → ℝ≥0∞)
    (h : ∀ F : Finset G, ∃ μ : Measure (G → Bool), IsProbabilityMeasure μ ∧
      ∀ A : Finset G, A ⊆ F → μ (bitsToSet ⁻¹' inclusionEvent A) = p A) :
    ∃ μ : Measure (Set G), IsProbabilityMeasure μ ∧ ∀ A, μ (inclusionEvent A) = p A := by
  classical
  let C := fun A : Finset G => {μ : ProbabilityMeasure (G → Bool) |
    (μ : Measure (G → Bool)) (bitsToSet ⁻¹' inclusionEvent A) = p A}
  have hc (A) : IsClosed (C A) := by
    apply isClosed_eq _ continuous_const
    apply continuous_iff_continuousAt.mpr
    intro μ
    have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
      (μs := id) (μ := μ) tendsto_id (bits_clopen A)
    simpa [ProbabilityMeasure.coeFn_def,Function.comp_def,ENNReal.coe_toNNReal,measure_ne_top]
      using (ENNReal.continuous_coe.tendsto _).comp ht
  have hf (s : Finset (Finset G)) : (⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨μ,hμ,he⟩ := h (s.biUnion id)
    refine ⟨⟨μ,hμ⟩,Set.mem_iInter₂.mpr fun A hA => he A ?_⟩
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨A,hA,hx⟩
  obtain ⟨μ,hμ⟩ := CompactSpace.iInter_nonempty hc hf
  refine ⟨(μ : Measure (G → Bool)).map bitsToSet,
    Measure.isProbabilityMeasure_map bits_measurable.aemeasurable,fun A => ?_⟩
  rw [Measure.map_apply bits_measurable (inclusion_measurable A)]
  exact Set.mem_iInter.mp hμ A

end
end Entropy
