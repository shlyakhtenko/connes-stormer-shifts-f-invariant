import Entropy.Matrix.Cylinders

namespace Entropy
open MeasureTheory MeasurableSpace Matrix
open scoped ENNReal
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type} [DecidableEq ι] [Fintype ι] [MulAction (FreeGroup ι) Ω]
  (mp : ∀ g : FreeGroup ι, MeasurePreserving (fun x : Ω => g • x) μ μ)
  {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

local notation "D" => Finset (FreeGroup ι)

def partitionRate (ι : Type) [DecidableEq ι] [Fintype ι] [MulAction (FreeGroup ι) Ω]
    (μ : Measure Ω) (p : Ω → K) :=
  f (ι := ι) (fun A => spectralSum (fun w => μ.real (wordEvent (itinerary (ι := ι) p) A w)))

def GeneratesModuloNull (ι : Type) [MulAction (FreeGroup ι) Ω] (μ : Measure Ω) (p : Ω → K) :=
  ∀ u : Set Ω, MeasurableSet u →
    ∃ v, MeasurableSet[generateFrom (coordinateEvents (itinerary (ι := ι) p))] v ∧ u =ᵐ[μ] v

def probabilityPair (μ : Measure Ω) [IsProbabilityMeasure μ] :=
  modularPair (multiplicationModel (boundedFunctions μ))

theorem probability_recovery (p : Ω → K) (hp : ∀ i, MeasurableSet {x | p x = i})
    (hg : GeneratesModuloNull ι μ p) :
    ∃ (T : AlgebraData) (S : TensorSystem (FreeGroup ι) T)
      (φ : Channel T (boundedAlgebra μ))
      (q : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A K))
      (u : ChannelFamily (boundedAlgebra μ) (fun A : D => Config A K)),
      Generating (functionPredual μ) S (inducedAction mp) φ ∧
      (∀ A, u.ch A = projectedRestriction S q φ A) ∧
      (∀ g, Translates u (Equiv.mulLeft g) (inducedAction mp g)) ∧
      (let h := fun A => matrixSiteEntropy (probabilityPair μ) (u.ch A)
       let c := fun A => sInf (matrixTestValues (probabilityPair μ) (u.ch A))
       leftRightValue h c h c = some (partitionRate ι μ p)) := by
  letI : TopologicalSpace K := ⊥
  letI : DiscreteTopology K := ⟨rfl⟩
  let T := shiftAlgebra (FreeGroup ι) K
  let S := classicalSystem (FreeGroup ι) K
  let j : (K → ℂ) ≃⋆ₐ[ℂ] S.base := StarAlgEquiv.refl
  let r := concreteFunctions (boundedFunctions μ)
  obtain ⟨φ,q,hφ,hq,_,hv⟩ := bowen_action r (functionPredual μ)
    (concrete_indicators _) function_normal S j (inducedAction mp) mp
    (fun g x => pull_ae mp g x) p hp hg
  let inc := fun A => (homChannel (A := (S.block A).toAlgebraData) (B := T)
    (S.incl A)).comp (q A).project
  let a := labelChannel (pointLabels (B := S.base.toAlgebraData) j)
  let l := localUnits S.site S.commute a
  have hi : ∀ A i k, inc A (single i k 1) = tensorWord l i k := hq
  refine ⟨T,S,φ,q,tensorFamily l inc hi φ,hφ,?_,?_,?_⟩
  · intro A
    apply channel_ext
    intro x
    rfl
  · intro g A
    refine ⟨mapConfig (Equiv.mulLeft g) A,?_⟩
    exact tensorFamily_shift l (Equiv.mulLeft g) (S.shift g)
      (fun i _ _ => (S.shifted g i _).symm) inc hi φ (inducedAction mp g) (hφ.2.1 g) A
  · simp only [sum_tests_eq] at hv
    exact hv

omit [DecidableEq ι] [Fintype ι] in
theorem probability_form (x y : boundedAlgebra μ) :
    (probabilityPair μ).form x y =
      ∫ z, (boundedFunctions μ).rep (x * y) z ∂μ := by
  let r := boundedFunctions μ
  let s := multiplicationModel r
  change (modularPair s).form x y = _
  rw [modular_formula,(concreteFunctions r).right y,← s.mul]
  exact vector_state r (x*y)

omit [DecidableEq ι] [Fintype ι] in
theorem probability_invariant (g : FreeGroup ι) (x y : boundedAlgebra μ) :
    (probabilityPair μ).form (inducedAction mp g x) (inducedAction mp g y) =
      (probabilityPair μ).form x y := by
  let α : FreeGroup ι →* ((boundedAlgebra μ).carrier ≃⋆ₐ[ℂ] (boundedAlgebra μ).carrier) :=
    inducedAction mp
  change (probabilityPair μ).form (α g x) (α g y) = _
  rw [probability_form,probability_form,← map_mul (α g)]
  let f := (boundedFunctions μ).rep (x*y)
  have hm : AEStronglyMeasurable (⇑f) (Measure.map (fun z => g⁻¹ • z) μ) := by
    rw [(mp g⁻¹).map_eq]
    exact Lp.aestronglyMeasurable f
  have he := integral_map (mp g⁻¹).measurable.aemeasurable hm
  rw [(mp g⁻¹).map_eq] at he
  refine Eq.trans (integral_congr_ae ?_) he.symm
  let b : (boundedAlgebra μ).carrier := x*y
  exact pull_ae mp g b

end
end Entropy
