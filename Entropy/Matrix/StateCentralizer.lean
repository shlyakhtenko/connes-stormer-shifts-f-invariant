import Entropy.Matrix.TransferCoefficients
import Entropy.Matrix.NormalAction

namespace Entropy
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) (ξ : H)

def vectorCentralizer : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {a | a ∈ N ∧ ∀ b ∈ N, ⟪ξ,a (b ξ)⟫_ℂ = ⟪ξ,b (a ξ)⟫_ℂ}
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,k⟩
    refine ⟨N.add_mem ha hb,fun x hx => ?_⟩
    simp [h x hx,k x hx]
  mul_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,k⟩
    refine ⟨N.mul_mem ha hb,fun x hx => ?_⟩
    exact (h (b*x) (N.mul_mem hb hx)).trans (k (x*a) (N.mul_mem hx ha))
  algebraMap_mem' := by
    intro c
    refine ⟨N.toStarSubalgebra.algebraMap_mem c,fun x _ => ?_⟩
    rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,Algebra.commutes]
  star_mem' := by
    rintro a ⟨ha,h⟩
    refine ⟨N.toStarSubalgebra.star_mem' ha,fun x hx => ?_⟩
    have ht := congrArg (star : ℂ → ℂ) (h (star x) (N.toStarSubalgebra.star_mem' hx))
    simp only [Complex.star_def,inner_conj_symm,← ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      star_mul,star_star] at ht
    exact ht.symm

theorem vectorCentralizer_closed : IsClosed (vectorCentralizer N ξ : Set (H →L[ℂ] H)) := by
  have hc : IsClosed (N : Set (H →L[ℂ] H)) := by
    rw [← N.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  change IsClosed ((N : Set (H →L[ℂ] H)) ∩
    {a | ∀ b ∈ N, ⟪ξ,a (b ξ)⟫_ℂ = ⟪ξ,b (a ξ)⟫_ℂ})
  simp only [Set.setOf_forall]
  exact hc.inter (isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) (by fun_prop))

instance centralizerComplete : CompleteSpace (vectorCentralizer N ξ) :=
  (vectorCentralizer_closed N ξ).completeSpace_coe

instance centralizerCStar : CStarAlgebra (vectorCentralizer N ξ) where

def centralizerData : AlgebraData where
  carrier := vectorCentralizer N ξ
  order := CStarAlgebra.spectralOrder _
  starOrder := CStarAlgebra.spectralOrderedRing _

def stateCentralizer := normalClosure (M := centralizerData N ξ)
  (vectorCentralizer N ξ).subtype

theorem stateCentralizer_iff (a : H →L[ℂ] H) :
    a ∈ stateCentralizer N ξ ↔ a ∈ N ∧ ∀ b ∈ N, ⟪ξ,a (b ξ)⟫_ℂ = ⟪ξ,b (a ξ)⟫_ℂ := by
  let j : centralizerData N ξ →⋆ₐ[ℂ] (H →L[ℂ] H) := (vectorCentralizer N ξ).subtype
  constructor
  · intro ha
    constructor
    · rw [← VonNeumannAlgebra.commutant_commutant N,VonNeumannAlgebra.mem_commutant_iff]
      intro b hb
      rw [stateCentralizer,normalClosure,VonNeumannAlgebra.mem_commutant_iff] at ha
      apply ha b
      apply (commutant_iff j b).mpr
      exact fun x => (VonNeumannAlgebra.mem_commutant_iff.mp hb) _ x.property.1
    intro b hb
    have he (x : centralizerData N ξ) :
        ⟪ξ,j x (b ξ)⟫_ℂ = 1 * ⟪star b ξ,j x ξ⟫_ℂ := by
      rw [one_mul,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
      exact x.property.2 b hb
    have ht := transfer_coefficient j ξ (b ξ) (star b ξ) ξ 1 he a ha
    rwa [one_mul,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at ht
  · intro ha
    exact (normalInclusion j (⟨a,ha⟩ : (vectorCentralizer N ξ))).property

variable {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem centralizer_local_test (a : H →L[ℂ] H) (ha : a ∈ normalClosure π) :
    a ∈ stateCentralizer (normalClosure π) ξ ↔
      ∀ x, ⟪ξ,a (π x ξ)⟫_ℂ = ⟪ξ,π x (a ξ)⟫_ℂ := by
  rw [stateCentralizer_iff]
  refine ⟨fun h x => h.2 _ (normalInclusion π x).property,fun h => ⟨ha,?_⟩⟩
  intro b hb
  have he (x : T) : ⟪star a ξ,π x ξ⟫_ℂ = 1 * ⟪ξ,π x (a ξ)⟫_ℂ := by
    rw [one_mul,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,h]
  have ht := transfer_coefficient π (star a ξ) ξ ξ (a ξ) 1 he b hb
  rwa [one_mul,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at ht

theorem centralizer_of_trace (ω : T →L[ℂ] ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a)
    (x : T) (hx : ∀ y, ω (x*y) = ω (y*x)) :
    π x ∈ stateCentralizer (normalClosure π) ξ := by
  apply (centralizer_local_test ξ π (π x) (normalInclusion π x).property).mpr
  intro y
  rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,← map_mul,
    ← map_mul,hw,hw,hx]

end
end Entropy
