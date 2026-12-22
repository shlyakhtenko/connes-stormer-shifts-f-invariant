import Entropy.Matrix.SampleMass
import Entropy.Matrix.LabelDiagonal
import Entropy.Matrix.LabelEvents

namespace Entropy
open MeasureTheory Matrix Finset
noncomputable section
variable {I K G : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [DecidableEq K] [Fintype K] (r : I → K) {A : Finset G}
  {T M : AlgebraData} (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : VectorPairing M H)
  (φ : Channel T M) (s : I → I)

theorem sampled_pair
    (hd : ∀ i k : Config A I,
      p.form (φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i i))
        (φ (tensorWord (localUnits S.site S.commute (baseHom S b)) k k)) =
        if i = k then configMass (fun x => (ν.real {x} : ℂ)) i else 0)
    (i k : Config A I) :
    p.form (φ (labelEvent s S b i)) (φ (labelEvent s S b k)) =
      if i = k then configMass (fun x => ((ν.map s).real {x} : ℂ)) i else 0 := by
  have hsum (f : Config A I → ℂ) :
      (if i = k then ∑ j, f j else 0) = ∑ j, if i = k then f j else 0 := by
    split <;> simp_all only [sum_const_zero]
  unfold labelEvent
  rw [map_sum,map_sum,map_sum,LinearMap.sum_apply,sampled_config_mass,hsum]
  apply sum_congr rfl
  intro j _
  rw [map_sum,sum_eq_single j]
  · by_cases hj : labels s j = i
    · subst i
      by_cases h : labels s j = k <;> simp [hd,h]
    · simp [hj]
  · intro t _ ht
    split <;> split <;> simp [hd,Ne.symm ht]
  · simp

end
end Entropy
