import Entropy.Channel.Value
import Entropy.Matrix.PartitionIndependence

namespace Entropy
open MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type} [DecidableEq ι] [Fintype ι] [MulAction (FreeGroup ι) Ω]
  (mp : ∀ g : FreeGroup ι, MeasurePreserving (fun x : Ω => g • x) μ μ)
  {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

def probabilityInvariant :=
  normalizedActionValue (probabilityPair μ) (functionPredual μ) (inducedAction mp)
    (probabilityPair μ) (functionPredual μ) (inducedAction mp)
    (wholeCenter _ _ _ (functions_commute (concreteFunctions (boundedFunctions μ))))

theorem probability_value (p : Ω → K) (hp : ∀ i, MeasurableSet {x | p x = i})
    (hg : GeneratesModuloNull ι μ p) :
    actionValue (probabilityPair μ) (functionPredual μ) (inducedAction mp) =
      some (partitionRate ι μ p) := by
  let s := multiplicationModel (boundedFunctions μ)
  apply actionValue_eq _ _ _ (probability_invariant mp) (modular_symmetry s)
    (modular_normal s _ function_normal)
  obtain ⟨T,S,φ,r,u,hφ,hu,tu,h⟩ := probability_recovery mp p hp hg
  letI : Subsingleton (Config (∅ : Finset (FreeGroup ι)) K) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  refine ⟨T,S,φ,(fun A => Config A K),inferInstance,inferInstance,inferInstance,
    inferInstance,r,u,hφ,hu,tu,?_⟩
  simpa only [leftRight_commutative] using h

theorem bowen_recovery (p : Ω → K) (hp : ∀ i, MeasurableSet {x | p x = i})
    (hg : GeneratesModuloNull ι μ p) :
    probabilityInvariant mp = some (partitionRate ι μ p) := by
  rw [probabilityInvariant,normalized_commutative,probability_value mp p hp hg]

end
end Entropy
