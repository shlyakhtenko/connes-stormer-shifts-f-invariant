import Entropy.Matrix.LabelShift
import Entropy.Matrix.OrbitBlocks
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace Entropy
open MeasureTheory Finset Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 950000
variable {G I : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
  [MeasurableSingletonClass I]

def nameEvent (A : Finset G) (w : Config A I) : Set (G → I) :=
  {x | ∀ i : A, x i = w i}

omit [Fintype I] [DecidableEq I] in
theorem name_measurable (A : Finset G) (w : Config A I) : MeasurableSet (nameEvent A w) := by
  simp only [nameEvent,Set.setOf_forall]
  exact MeasurableSet.iInter fun i => (show Measurable (fun x : G → I => x i.val) from measurable_pi_apply _) (measurableSet_singleton (w i))

omit [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem name_clopen [TopologicalSpace I] [DiscreteTopology I]
    (A : Finset G) (w : Config A I) : IsClopen (nameEvent A w) := by
  simp only [nameEvent,Set.setOf_forall]
  exact isClopen_iInter_of_finite (fun i : A =>
    (isClopen_discrete ({w i} : Set I)).preimage (continuous_apply i.val))

omit [DecidableEq I] in
theorem name_law [Countable G] (p : ∀ A : Finset G, Config A I → ℝ≥0∞)
    (h : ∀ F : Finset G, ∃ μ : Measure (G → I), IsProbabilityMeasure μ ∧
      ∀ A : Finset G, A ⊆ F → ∀ w, μ (nameEvent A w) = p A w) :
    ∃ μ : Measure (G → I), IsProbabilityMeasure μ ∧ ∀ A w, μ (nameEvent A w) = p A w := by
  classical
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  let C := fun A : Finset G => {μ : ProbabilityMeasure (G → I) |
    ∀ w, (μ : Measure (G → I)) (nameEvent A w) = p A w}
  have hc (A) : IsClosed (C A) := by
    simp only [C,Set.setOf_forall]
    apply isClosed_iInter
    intro w
    apply isClosed_eq _ continuous_const
    apply continuous_iff_continuousAt.mpr
    intro μ
    have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
      (μs := id) (μ := μ) tendsto_id (name_clopen A w)
    simpa [ProbabilityMeasure.coeFn_def,Function.comp_def,ENNReal.coe_toNNReal,measure_ne_top]
      using (ENNReal.continuous_coe.tendsto _).comp ht
  have hf (s : Finset (Finset G)) : (⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨μ,hμ,he⟩ := h (s.biUnion id)
    refine ⟨⟨μ,hμ⟩,Set.mem_iInter₂.mpr fun A hA => he A ?_⟩
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨A,hA,hx⟩
  obtain ⟨μ,hμ⟩ := CompactSpace.iInter_nonempty hc hf
  exact ⟨μ,μ.prop,fun A => Set.mem_iInter.mp hμ A⟩

end
end Entropy
