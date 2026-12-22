import Entropy.Matrix.Recovery

namespace Entropy
open MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type} [DecidableEq ι] [Fintype ι] [MulAction (FreeGroup ι) Ω]
  (mp : ∀ g : FreeGroup ι, MeasurePreserving (fun x : Ω => g • x) μ μ)
  {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

theorem bowen_all_channels (p : Ω → K) (hp : ∀ i, MeasurableSet {x | p x = i})
    (hg : GeneratesModuloNull ι μ p) :
    probabilityInvariant mp = some (partitionRate ι μ p) ∧
    ∀ x, realizesValue (probabilityPair μ) (functionPredual μ) (inducedAction mp) x ↔
      x = partitionRate ι μ p := by
  refine ⟨bowen_recovery mp p hp hg,fun x => ?_⟩
  have he := probability_value mp p hp hg
  constructor
  · intro hx
    let s := multiplicationModel (boundedFunctions μ)
    exact Option.some.inj ((actionValue_eq _ _ _ (probability_invariant mp) (modular_symmetry s)
      (modular_normal s _ function_normal) hx).symm.trans he)
  · rintro rfl
    unfold actionValue at he
    split at he
    · rename_i h
      exact (Option.some.inj he) ▸ h.choose_spec
    · contradiction

end
end Entropy
