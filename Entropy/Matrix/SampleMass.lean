import Entropy.Matrix.LabelTransfer
import Entropy.Matrix.Separated

namespace Entropy
open MeasureTheory Matrix Finset
noncomputable section
variable {I K G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [DecidableEq K] [Fintype K] (r : I → K) {A : Finset G}

omit [Nonempty I] in
theorem sampled_mass (s : I → I) (i : I) :
    (ν.map s).real {i} = ∑ j, if s j = i then ν.real {j} else 0 := by
  rw [map_measureReal_apply (measurable_of_finite s) (measurableSet_singleton i),
    ← sum_filter,sum_measureReal_singleton]
  congr 1
  ext j
  simp

omit [Nonempty I] in
theorem sampled_config_mass [DecidableEq G] (s : I → I) (i : Config A I) :
    configMass (fun x => ((ν.map s).real {x} : ℂ)) i =
      ∑ j : Config A I, if labels s j = i then configMass (fun x => (ν.real {x} : ℂ)) j else 0 := by
  unfold configMass
  simp_rw [sampled_mass,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero]
  rw [Fintype.prod_sum (κ := fun _ : A => I)]
  apply sum_congr rfl
  intro j _
  split
  · next h =>
      apply prod_congr rfl
      intro a _
      exact if_pos (show s (j a) = i a from congrFun h a)
  · next h =>
      obtain ⟨a,ha⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ a) (if_neg ha)

omit [MeasurableSpace I] [Fintype I] [DecidableEq I] [MeasurableSingletonClass I] [Fintype K] [DecidableEq K] in
theorem label_representatives :
    ∃ s : I → I, (∀ i, r (s i) = r i) ∧ (∀ i j, s i = s j ↔ r i = r j) ∧
      ∀ i, s (s i) = s i := by
  classical
  let f (k : K) := if h : ∃ i, r i = k then h.choose else Classical.arbitrary I
  have hf (i : I) : r (f (r i)) = r i := by
    have h : ∃ j, r j = r i := ⟨i,rfl⟩
    simp only [f,dif_pos h,h.choose_spec]
  exact ⟨fun i => f (r i),hf,fun i j => ⟨fun h => (hf i).symm.trans
    ((congrArg r h).trans (hf j)),congrArg f⟩,fun i => congrArg f (hf i)⟩

omit [Nonempty I] in
theorem sampled_entropy (s : I → I) (hs : ∀ i, r (s i) = r i)
    (he : ∀ i j, s i = s j ↔ r i = r j) :
    spectralSum (fun i => (ν.map s).real {i}) =
      spectralSum (fun k => ∑ i, if r i = k then ν.real {i} else 0) := by
  unfold spectralSum
  rw [← sum_fiberwise univ r]
  apply sum_congr rfl
  intro k _
  by_cases hk : ∃ i, r i = k
  · obtain ⟨i,rfl⟩ := hk
    rw [sum_eq_single (s i)]
    · simp only [sampled_mass,he]
    · intro j hj hji
      have hj' := (mem_filter.mp hj).2
      have hn (t : I) : s t ≠ j := by
        intro ht
        exact hji (ht.symm.trans ((he t i).mpr ((hs t).symm.trans
          ((congrArg r ht).trans hj'))))
      simp [sampled_mass,hn]
    · simp [hs]
  · push Not at hk
    simp [hk]

end
end Entropy
