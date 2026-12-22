import Entropy.Matrix.SampleMass

namespace Entropy
open MeasureTheory Finset
noncomputable section

variable {I : Type} [Fintype I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

theorem finite_site_law (q : I → ℝ) (hq : ∀ i, 0 < q i) (ht : ∑ i, q i = 1) :
    ∃ ν : Measure I, IsProbabilityMeasure ν ∧ ∀ i, ν.real {i} = q i := by
  let ν : Measure I := Measure.sum fun i => ENNReal.ofReal (q i) • Measure.dirac i
  refine ⟨ν,⟨?_⟩,?_⟩
  · simp only [ν,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,Measure.smul_apply,
      smul_eq_mul,Measure.dirac_apply' _ MeasurableSet.univ,Set.indicator_of_mem,
      Set.mem_univ,Pi.one_apply,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hq i).le),ht,ENNReal.ofReal_one]
  intro i
  rw [measureReal_def]
  simp only [ν,Measure.sum_apply _ (measurableSet_singleton i),tsum_fintype,
    Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton i)]
  rw [sum_eq_single i]
  · simp [(hq i).le]
  · intro j _ hj
    simp [hj]
  · simp

end
end Entropy
