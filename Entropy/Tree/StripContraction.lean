import Entropy.Tree.StripAverage

namespace Entropy
open MeasureTheory
noncomputable section
variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  (ρ τ : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]

theorem variation_event_formula :
    ∃ A : Set X, discreteVariation ρ τ = 2*(ρ.real A - τ.real A) := by
  classical
  let A := {x | τ.real {x} ≤ ρ.real {x}}
  refine ⟨A,?_⟩
  have k := (point_mass_sum ρ).sub (point_mass_sum τ)
  rw [probReal_univ,probReal_univ,sub_self] at k
  have h := (((mass_series ρ A).sub (mass_series τ A)).mul_left (2 : ℝ)).sub k
  rw [sub_zero] at h
  apply HasSum.tsum_eq
  refine h.congr_fun (fun x => ?_)
  symm
  change 2 * (A.indicator (fun y => ρ.real {y}) x - A.indicator (fun y => τ.real {y}) x) -
    (ρ.real {x} - τ.real {x}) = |ρ.real {x} - τ.real {x}|
  by_cases hx : x ∈ A
  · have e : τ.real {x} ≤ ρ.real {x} := hx
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,abs_of_nonneg (sub_nonneg.mpr e)]
    ring
  · have e : ρ.real {x} < τ.real {x} := lt_of_not_ge hx
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,abs_of_neg (sub_neg.mpr e)]
    ring

variable {G : Type} [Group G] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]
  [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo]

def tailTests (F : Set G) (μ ν : Measure (Set G)) (ε : ℝ) :=
  ∀ b : Set G → ℝ, Measurable b → (∀ S, 0 ≤ b S ∧ b S ≤ 1) →
    (∀ S T : Set G, (∀ x ∉ F, x ∈ S ↔ x ∈ T) → b S = b T) →
    |(∫ S, b S ∂μ) - ∫ S, b S ∂ν| ≤ ε

theorem strip_real (f : ℕ → G) (n : ℕ) (i : RankTwo → G) (μ : Measure (Set G))
    (A : Set RankTwo) :
    (stripAverage f n i μ).real A = ∫ S, (stripLaw f n i S).real A ∂μ := by
  have hm := A.to_countable.measurableSet
  rw [stripAverage,measureReal_def,Measure.bind_apply hm (strip_measurable_right f n i).aemeasurable]
  symm
  apply integral_toReal ((Measure.measurable_coe hm).comp (strip_measurable_right f n i)).aemeasurable
  exact Filter.Eventually.of_forall fun S => measure_lt_top (ProbabilityTheory.uniformOn _) _

theorem strip_contraction (f : ℕ → G) (n : ℕ) (i : RankTwo → G)
    {μ ν : Measure (Set G)} [IsProbabilityMeasure (stripAverage f n i μ)]
    [IsProbabilityMeasure (stripAverage f n i ν)] {F : Set G} {ε : ℝ}
    (hF : F ⊆ enlargement f i n) (h : tailTests F μ ν ε) :
    discreteVariation (stripAverage f n i μ) (stripAverage f n i ν) ≤ 2*ε := by
  obtain ⟨A,e⟩ := variation_event_formula (stripAverage f n i μ) (stripAverage f n i ν)
  rw [e,strip_real,strip_real]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (le_abs_self _).trans
  apply h
  · exact ((Measure.measurable_coe A.to_countable.measurableSet).comp
      (strip_measurable_right f n i)).ennreal_toReal
  · intro S
    unfold stripLaw
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  intro S T he
  unfold stripLaw
  rw [first_strip_tail f i S n T (fun x hx => he x (fun h => hx (hF h)))]

end
end Entropy
