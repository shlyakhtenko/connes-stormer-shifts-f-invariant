import Entropy.Matrix.LabelShift
import Entropy.Matrix.Factor

namespace Entropy
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {M Z : AlgebraData} {H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (p : VectorPairing M H) (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
  (q : VectorPairing Z K) (d : StrongDual ℂ Y ≃ₗᵢ[ℂ] Z)
  (β : FreeGroup ι →* (Z ≃⋆ₐ[ℂ] Z))

def scalarInclusion (hs : ∀ z : Z, ∃ c : ℂ, z = c • (1 : Z)) : Z →⋆ₐ[ℂ] M where
  toFun z := q.form 1 z • (1 : M)
  map_zero' := by simp
  map_one' := by simp [q.unit]
  map_add' := by intros; simp [add_smul]
  map_mul' z w := by
    obtain ⟨c,rfl⟩ := hs z
    simp [q.unit,smul_smul,mul_comm]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one,q.unit]
  map_star' z := by
    obtain ⟨c,rfl⟩ := hs z
    simp [star_smul,q.unit]

omit [DecidableEq ι] [Fintype ι] [CompleteSpace X] [CompleteSpace Y] in
theorem scalar_center
    (hc : ∀ a : M, (∀ b : M, Commute a b) → ∃ c : ℂ, a = c • (1 : M))
    (hs : ∀ z : Z, ∃ c : ℂ, z = c • (1 : Z))
    (hn : ∃ y : Y, ∀ z : Z, q.form 1 z = d.symm z y) :
    Nonempty (CenterRestriction p e α q d β) := by
  let f : Z →⋆ₐ[ℂ] M := scalarInclusion q hs
  have hf (c : ℂ) : f (c • (1 : Z)) = c • (1 : M) := by rw [map_smul,map_one]
  refine ⟨⟨f,?_,?_,?_,?_,?_⟩⟩
  · intro z w he
    obtain ⟨c,rfl⟩ := hs z
    obtain ⟨v,rfl⟩ := hs w
    rw [hf,hf] at he
    have h := congrArg (p.form 1) he
    simp [p.unit] at h
    rw [h]
  · intro a
    constructor
    · rintro ⟨z,rfl⟩ b
      obtain ⟨c,rfl⟩ := hs z
      rw [hf]
      show _ * b = b * _
      rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    · intro h
      obtain ⟨c,rfl⟩ := hc a h
      exact ⟨_,hf c⟩
  · intro g z
    obtain ⟨c,rfl⟩ := hs z
    simp
  · intro z w
    obtain ⟨c,rfl⟩ := hs z
    obtain ⟨v,rfl⟩ := hs w
    simp [p.unit,q.unit]
  · intro x
    obtain ⟨y,hy⟩ := hn
    refine ⟨e.symm 1 x • y,fun z => ?_⟩
    change e.symm (q.form 1 z • (1 : M)) x = _
    rw [map_smul,ContinuousLinearMap.smul_apply,map_smul,hy,smul_eq_mul,smul_eq_mul,mul_comm]

theorem singleton_scalars {Ω : Type} [MeasurableSpace Ω] [Unique Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : boundedAlgebra μ) :
    ∃ c : ℂ, z = c • (1 : boundedAlgebra μ) := by
  let r := boundedFunctions μ
  let c := r.rep z default
  refine ⟨c,r.rep.injective ?_⟩
  rw [map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c (r.rep 1),r.unit] with t h ht
  rw [h,Pi.smul_apply,ht,smul_eq_mul,mul_one,Unique.eq_default t]

attribute [local instance] labelShift

abbrev pointLaw := Measure.dirac ()

theorem point_value (ι : Type) [DecidableEq ι] [Fintype ι] :
    actionValue (probabilityPair (labelMeasure pointLaw ι))
      (functionPredual (labelMeasure pointLaw ι))
      (inducedAction (label_preserving (ι := ι) pointLaw)) = some ((0 : ℝ) : EReal) := by
  have h := classical_shift_value pointLaw ι
  rw [probabilityInvariant,normalized_commutative] at h
  simpa [spectralSum,pointLaw,measureReal_def] using h

omit [CompleteSpace X] in
theorem normalized_factor_value
    (hc : ∀ a : M, (∀ b : M, Commute a b) → ∃ c : ℂ, a = c • (1 : M))
    (t : ℝ) (hv : actionValue p e α = some ((2*t : ℝ) : EReal)) :
    let μ := labelMeasure pointLaw ι
    let β := inducedAction (label_preserving (ι := ι) pointLaw)
    ∃ c : CenterRestriction p e α (probabilityPair μ) (functionPredual μ) β,
      normalizedActionValue p e α (probabilityPair μ) (functionPredual μ) β c =
        some (t : EReal) := by
  intro μ β
  obtain ⟨c⟩ := scalar_center p e α (probabilityPair μ) (functionPredual μ) β
    hc (singleton_scalars μ) (modular_normal (multiplicationModel (boundedFunctions μ))
      (functionPredual μ) function_normal 1)
  refine ⟨c,?_⟩
  unfold normalizedActionValue
  rw [hv,show actionValue (probabilityPair μ) (functionPredual μ) β = some ((0 : ℝ) : EReal)
    from point_value ι,normalize_finite]
  congr 2
  ring

end
end Entropy
