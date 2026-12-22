import Entropy.Tree.FiniteJoint
import Entropy.Tree.StripAverage

namespace Entropy
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {G I : Type} [MeasurableSpace I]

theorem inclusion_measure_measurable (μ : I → Measure (Set G)) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ A, Measurable (fun i => μ i (inclusionEvent A))) : Measurable μ := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro S hS
  refine MeasurableSpace.induction_on_inter (C := fun S _ => Measurable fun i => μ i S)
    inclusion_generates ?_ ?_ ?_ ?_ ?_ S hS
  · rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ _
    refine ⟨A ∪ B,?_⟩
    ext T
    simp only [inclusionEvent,Set.mem_setOf_eq,Set.mem_inter_iff,Finset.mem_union]
    grind
  · simp
  · rintro _ ⟨A,rfl⟩
    exact h A
  · intro t ht hm
    simp only [measure_compl ht (measure_ne_top _ _),measure_univ]
    exact measurable_const.sub hm
  intro f hd hf hm
  simp only [measure_iUnion hd hf]
  exact Measurable.tsum hm

theorem inclusion_kernel (ρ : Measure I) (p : Finset G → I → ℝ≥0∞)
    (hm : ∀ A, Measurable (p A))
    (he : ∀ᵐ i ∂ρ, ∃ μ : Measure (Set G), IsProbabilityMeasure μ ∧
      ∀ A, μ (inclusionEvent A) = p A i) :
    ∃ κ : Kernel I (Set G), IsMarkovKernel κ ∧
      ∀ᵐ i ∂ρ, ∀ A, κ i (inclusionEvent A) = p A i := by
  classical
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let δ := Measure.dirac (∅ : Set G)
  have hall (i : I) : ∃ μ : Measure (Set G), IsProbabilityMeasure μ ∧
      ∀ A, μ (inclusionEvent A) = if i ∈ N then δ (inclusionEvent A) else p A i := by
    by_cases hi : i ∈ N
    · exact ⟨δ,inferInstance,fun A => by simp [hi]⟩
    simp only [if_neg hi]
    exact of_not_not (fun h => hi (hN h))
  choose μ hμ hd using hall
  have hmeas : Measurable μ := by
    apply inclusion_measure_measurable
    intro A
    simp only [hd]
    exact Measurable.ite hNm measurable_const (hm A)
  refine ⟨⟨μ,hmeas⟩,⟨hμ⟩,?_⟩
  filter_upwards [ae_iff.mpr (show ρ {i | ¬i ∉ N} = 0 by simpa using hN0)] with i hi
  intro A
  exact (hd i A).trans (if_neg hi)

end
end Entropy
