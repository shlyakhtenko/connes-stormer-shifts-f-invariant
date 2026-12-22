import Mathlib.Analysis.Normed.Group.InfiniteSum
import Entropy.Tree.Connected
import Entropy.External.GaboriauLyons
import Mathlib.MeasureTheory.Measure.Real

namespace Entropy
open MeasureTheory FreeGroup Filter
noncomputable section

def firstLetter (i : Fin 2) (b : Bool) : Set RankTwo :=
  {x | ∃ w, x.toWord = (i,b) :: w}

theorem first_letter_disjoint {i j : Fin 2} {b c : Bool} (h : (i,b) ≠ (j,c)) :
    Disjoint (firstLetter i b) (firstLetter j c) := by
  rw [Set.disjoint_left]
  rintro x ⟨w,hx⟩ ⟨v,hv⟩
  exact h (List.cons.inj (hx.symm.trans hv)).1

section Cones
variable [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo]

def coneDrift (μ : Measure RankTwo) (i : Fin 2) :=
  μ.real ((fun x => of i*x) ⁻¹' firstLetter i true) - μ.real (firstLetter i true)

theorem cone_drift_bound (μ : Measure RankTwo) [IsProbabilityMeasure μ] :
    1 ≤ coneDrift μ 0 + coneDrift μ 1 := by
  have hm (A : Set RankTwo) : MeasurableSet A := A.to_countable.measurableSet
  let C (i : Fin 2) := firstLetter i true ∪ firstLetter i false
  have h (i : Fin 2) : 1 ≤ μ.real (C i) + coneDrift μ i := by
    have hs : (firstLetter i false)ᶜ ⊆ (fun x => of i*x) ⁻¹' firstLetter i true := by
      intro x hx
      rcases word_step i x with h|h
      · exact ⟨_,h⟩
      · exact (hx ⟨_,h⟩).elim
    have hk := measureReal_mono (μ := μ) hs
    rw [measureReal_compl (hm _),probReal_univ] at hk
    unfold C coneDrift
    rw [measureReal_union (first_letter_disjoint (by simp)) (hm _)]
    linarith
  have hd : Disjoint (C 0) (C 1) := by
    unfold C
    rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
    exact ⟨⟨first_letter_disjoint (by decide),first_letter_disjoint (by decide)⟩,
      ⟨first_letter_disjoint (by decide),first_letter_disjoint (by decide)⟩⟩
  have hu := measureReal_mono (μ := μ) (Set.subset_univ (C 0 ∪ C 1))
  rw [probReal_univ,measureReal_union hd (hm _)] at hu
  linarith [h 0,h 1]

theorem no_rank_two_probabilities (μ : ℕ → Measure RankTwo)
    [∀ n, IsProbabilityMeasure (μ n)]
    (h : ∀ s : RankTwo, ∀ A : Set RankTwo, Tendsto
      (fun n => (μ n).real ((fun x => s⁻¹*x) ⁻¹' A) - (μ n).real A) atTop (nhds 0)) :
    False := by
  have k (i : Fin 2) : Tendsto (fun n => coneDrift (μ n) i) atTop (nhds 0) := by
    simpa only [coneDrift,inv_inv] using h (of i)⁻¹ (firstLetter i true)
  have e := ge_of_tendsto ((k 0).add (k 1)) (Eventually.of_forall fun n => cone_drift_bound (μ n))
  norm_num at e

end Cones

section Countable
variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  (ρ τ : Measure X) [IsFiniteMeasure ρ] [IsFiniteMeasure τ]

def discreteVariation (ρ τ : Measure X) := ∑' x : X, |ρ.real {x} - τ.real {x}|

theorem mass_series (A : Set X) : HasSum (A.indicator (fun x => ρ.real {x})) (ρ.real A) := by
  classical
  have h := Measure.tsum_indicator_apply_singleton ρ A A.to_countable.measurableSet
  have hn := h.trans_ne (measure_ne_top ρ A)
  have he := ENNReal.hasSum_toReal hn
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hn),h] at he
  convert he using 1
  ext x
  by_cases hx : x ∈ A <;> simp [hx,measureReal_def]

theorem point_mass_sum : HasSum (fun x => ρ.real {x}) (ρ.real Set.univ) := by
  simpa using mass_series ρ Set.univ

theorem event_variation (A : Set X) :
    |ρ.real A - τ.real A| ≤ discreteVariation ρ τ := by
  have h := (mass_series ρ A).sub (mass_series τ A)
  have k := (point_mass_sum ρ).sub (point_mass_sum τ)
  have e := h.summable.abs
  rw [← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm (f := fun x => A.indicator (fun y => ρ.real {y}) x -
    A.indicator (fun y => τ.real {y}) x) e).trans (Summable.tsum_le_tsum ?_ e k.summable.abs)
  intro x
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx,abs_nonneg]

end Countable

variable [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo]

theorem no_rank_two_reiter (μ : ℕ → Measure RankTwo)
    [∀ n, IsProbabilityMeasure (μ n)]
    (h : ∀ s : RankTwo, Tendsto
      (fun n => discreteVariation ((μ n).map (fun x => s⁻¹*x)) (μ n)) atTop (nhds 0)) :
    False := by
  apply no_rank_two_probabilities μ
  intro s A
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (h s)
  intro n
  have e := event_variation ((μ n).map (fun x => s⁻¹*x)) (μ n) A
  rw [measureReal_def,Measure.map_apply (measurable_of_countable _) A.to_countable.measurableSet] at e
  rw [Real.norm_eq_abs]
  exact e

end
end Entropy
