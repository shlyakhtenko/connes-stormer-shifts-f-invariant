import Entropy.Matrix.Probability

namespace Entropy
open MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type} [DecidableEq ι] [Fintype ι] [MulAction (FreeGroup ι) Ω]
  (mp : ∀ g : FreeGroup ι, MeasurePreserving (fun x : Ω => g • x) μ μ)
  {K J : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype J] [DecidableEq J] [Nonempty J]
local notation "D" => Finset (FreeGroup ι)

theorem value_spec {a c : D → ℝ} {x : EReal}
    (h : leftRightValue a c a c = some x) :
    (f a ≠ (⊥ : EReal) ∨ f c ≠ (⊥ : EReal)) ∧ f a - f c = x := by
  rw [leftRight_commutative,channelValue] at h
  split at h
  · exact ⟨by assumption,Option.some.inj h⟩
  · contradiction

include mp in
theorem bowen_partition_independent (p : Ω → K) (q : Ω → J)
    (hp : ∀ i, MeasurableSet {x | p x = i}) (hq : ∀ i, MeasurableSet {x | q x = i})
    (gp : GeneratesModuloNull ι μ p) (gq : GeneratesModuloNull ι μ q) :
    partitionRate ι μ p = partitionRate ι μ q := by
  obtain ⟨T,S,φ,r,u,hφ,hu,tu,h⟩ := probability_recovery mp p hp gp
  obtain ⟨T',S',ψ,r',v,hψ,hv,tv,h'⟩ := probability_recovery mp q hq gq
  letI : Subsingleton (Config (∅ : D) K) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  letI : Subsingleton (Config (∅ : D) J) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  simp only [hu] at h
  simp only [hv] at h'
  obtain ⟨ha,ea⟩ := value_spec h
  obtain ⟨hb,eb⟩ := value_spec h'
  let s := multiplicationModel (boundedFunctions μ)
  have e := compatible_independence (probabilityPair μ) (functionPredual μ)
    (inducedAction mp) S S' r r' φ ψ u v hu hv tu tv (probability_invariant mp)
    (modular_symmetry s) (modular_normal s _ function_normal) hφ hψ ha hb
    (MulEquiv.refl _) (MulEquiv.refl _)
  have hs : basisShift (MulEquiv.refl (FreeGroup ι)) = shift := rfl
  simp only [hs,basisInf_shift] at e
  exact ea.symm.trans (e.trans eb)

end
end Entropy
