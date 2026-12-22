import Entropy.Matrix.InducedNormal

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 80000
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : AlgebraData} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
  (W : I → H →L[ℂ] K)

attribute [local instance] vpGroup vpSpace
variable (hi : ∀ i x z, W i (π x z) = ρ x (W i z))
  (hd : DenseRange (inducedSum (normalClosure π) W 1))

include hi in
theorem intertwiner_commutant (T : K →L[ℂ] K) (ht : T ∈ representationCommutant ρ)
    (i j : I) : (W i).adjoint.comp (T.comp (W j)) ∈ (normalClosure π).commutant := by
  rw [normalClosure,commutant_commutant,commutant_iff]
  intro x
  have ha : (W i).comp (π (star x)) = (ρ (star x)).comp (W i) :=
    ContinuousLinearMap.ext (hi i (star x))
  rw [map_star,map_star] at ha
  have he := congrArg ContinuousLinearMap.adjoint ha
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint] at he
  ext z
  change ((π x).comp (W i).adjoint) (T (W j z)) = (W i).adjoint (T (W j (π x z)))
  rw [he,hi,ContinuousLinearMap.comp_apply]
  exact congrArg (W i).adjoint (DFunLike.congr_fun ((commutant_iff ρ T).mp ht x) (W j z))

include hi in
theorem intertwiner_cross (i j : I) :
    (W i).adjoint.comp (W j) ∈ (normalClosure π).commutant :=
  intertwiner_commutant π ρ W hi 1 (representationCommutant ρ).one_mem i j

include hi hd in
theorem normal_action_extension :
    ∃ Φ : (normalClosure π).toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K),
      (∀ x, Φ (normalInclusion π x) = ρ x) ∧
      (∀ a i z, Φ a (W i z) = W i (a.val z)) ∧
      (∀ x y, ∃ w : vectorSpacePredual (normalClosure π),
        ∀ a, ⟪x,Φ a y⟫_ℂ = (concretePredual (normalClosure π)).symm a w) ∧
      ∀ a, Φ a ∈ normalClosure ρ := by
  let N := normalClosure π
  have hc := intertwiner_cross π ρ W hi
  let Φ := inducedHom N W hc hd
  have ha (a : N.toStarSubalgebra) (i : I) (z : H) : Φ a (W i z) = W i (a.val z) :=
    induced_apply N W hc hd a i z
  refine ⟨Φ,?_,ha,induced_normal N W hc hd,?_⟩
  · intro x
    exact induced_ext N W hd (fun i z => (ha _ i z).trans (hi i x z))
  intro a
  apply mem_commutant_iff.mpr
  intro T ht
  apply induced_ext N W hd
  intro j y
  apply ext_inner_left ℂ
  refine induced_induction N W hd
    (P := fun z => ⟪z,(T * Φ a) (W j y)⟫_ℂ = ⟪z,(Φ a * T) (W j y)⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
    (fun x y hx hy => by simp only [inner_add_left,hx,hy])
    (fun r x hx => by simp only [inner_smul_left,hx]) ?_
  intro i x
  have h := mem_commutant_iff.mp (intertwiner_commutant π ρ W hi T ht i j) a.val a.property
  simp only [ContinuousLinearMap.mul_apply,ha]
  rw [← ContinuousLinearMap.adjoint_inner_left (Φ a),← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,ha,← ContinuousLinearMap.adjoint_inner_right (W i),
    ← ContinuousLinearMap.adjoint_inner_right (W i) ((star a).val x)]
  change _ = ⟪star a.val x,(W i).adjoint (T (W j y))⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun z => ⟪x,z⟫_ℂ) (DFunLike.congr_fun h.symm y)

end
end Entropy
