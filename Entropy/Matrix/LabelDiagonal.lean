import Entropy.Matrix.LabelTransfer
import Entropy.Matrix.Separated

namespace Entropy
open MeasureTheory Matrix Finset
noncomputable section
variable {I K G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [DecidableEq K] [Fintype K] (r : I → K) {A : Finset G}

theorem label_diagonal (i k : I) :
    (labelDensity ν r).matrix (i,k) (i,k) = if i = k then (ν.real {i} : ℂ) else 0 := by
  unfold labelDensity
  rw [hs_density r _ _ _ (labelPinching r) (fun _ => rfl),match_entry]
  simp [siteAmplitude,rootMass,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt measureReal_nonneg]

theorem label_diagonal_power (i k : Config A I) :
    (∏ g : A, (labelDensity ν r).matrix (i g,k g) (i g,k g)) =
      if i = k then configMass (fun x => (ν.real {x} : ℂ)) i else 0 := by
  simp_rw [label_diagonal]
  by_cases h : i = k
  · subst k; simp [configMass]
  · rw [if_neg h]
    obtain ⟨g,hg⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ g) (if_neg hg)

theorem copied_label_power (i j k t : Config A I) :
    (∏ g : A, (labelDensity ν id).matrix (i g,j g) (k g,t g)) =
      if k = i ∧ j = t ∧ i = j then configMass (fun x => (ν.real {x} : ℂ)) i else 0 := by
  by_cases h : k = i ∧ j = t ∧ i = j
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp [label_diagonal,configMass]
  rw [if_neg h]
  have he : ∃ g, ¬ (i g = j g ∧ k g = t g ∧ i g = k g) := by
    by_contra! hc
    exact h ⟨funext fun g => (hc g).2.2.symm,funext fun g =>
      (hc g).1.symm.trans ((hc g).2.2.trans (hc g).2.1),funext fun g => (hc g).1⟩
  obtain ⟨g,hg⟩ := he
  apply prod_eq_zero (mem_univ g)
  unfold labelDensity
  rw [hs_density id _ _ _ (labelPinching id) (fun _ => rfl),match_entry]
  exact if_neg hg

end
end Entropy
