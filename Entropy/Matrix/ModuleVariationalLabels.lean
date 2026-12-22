import Entropy.Matrix.ModuleVariationalInduction
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (N : VonNeumannAlgebra H)
  (ρ : N.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))

def moduleLiftPartition [Fintype I] [DecidableEq I]
    (P : LabelPartition I (operatorData H)) (hp : partitionAlgebra P ≤ N) :
    LabelPartition I (operatorData K) where
  atom i := ρ ⟨_,hp (partition_mem P i)⟩
  total := by
    change ∑ i, ρ (⟨_,hp (partition_mem P i)⟩ : N.toStarSubalgebra) = 1
    rw [← map_sum,← map_one ρ]
    apply congrArg ρ
    apply Subtype.ext
    simpa using projection_total P
  ortho i k := by
    change ρ _ * ρ _ = if i = k then ρ _ else 0
    rw [← map_mul,← map_zero ρ,← apply_ite ρ]
    apply congrArg ρ
    apply Subtype.ext
    split
    · next h => exact (projection_ortho P i k).trans (if_pos h)
    · next h => exact (projection_ortho P i k).trans (if_neg h)
  adj i := by
    change star (ρ _) = ρ _
    rw [← map_star]
    apply congrArg ρ
    exact Subtype.ext (projection_adjoint P i)

variable {J : Type} {L : J → Type} [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)]
  (P : ∀ k, LabelPartition (L k) (operatorData H))
  (Q : ∀ k, LabelPartition (L k) (operatorData K))
  (C : VonNeumannAlgebra H) (D : VonNeumannAlgebra K)
  (hp : sSup (range (fun k => partitionAlgebra (P k))) = C)
  (hq : sSup (range (fun k => partitionAlgebra (Q k))) = D)
  {α : Type} (W : α → H →L[ℂ] K)
  (hd : DenseRange (inducedSum N W 1))
  (hw : ∀ (x : N.toStarSubalgebra) i a, ρ x (W i a) = W i (x.val a))
  (hl : ∀ k r i a, projectionAtom (Q k) r (W i a) = W i (projectionAtom (P k) r a))

include hp hq hl in
theorem module_column_compression {y : K →L[ℂ] K} (hy : y ∈ D.commutant) (i l : α) :
    (W i).adjoint.comp (y.comp (W l)) ∈ C.commutant := by
  apply (partition_commutant P C hp _).mpr
  intro k r
  have h := (partition_commutant Q D hq _).mp hy k r
  apply ContinuousLinearMap.ext
  intro b
  apply ext_inner_left ℂ
  intro a
  have h₁ := congrArg (fun z : K →L[ℂ] K => ⟪W i a,z (W l b)⟫_ℂ) h
  dsimp only [ContinuousLinearMap.mul_apply] at h₁
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    projection_adjoint,hl,hl] at h₁
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    projection_adjoint,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
  exact h₁

include hp hq hl hd hw in
theorem module_column_image (x : N.toStarSubalgebra) (hx : x.val ∈ C) :
    ρ x ∈ D := by
  rw [← commutant_commutant D,mem_commutant_iff]
  intro y hy
  apply induced_ext N W hd
  intro l b
  apply ext_inner_left ℂ
  refine induced_induction N W hd
    (P := fun z => ⟪z,(y * ρ x) (W l b)⟫_ℂ = ⟪z,(ρ x * y) (W l b)⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
    (fun _ _ h k => by simp only [inner_add_left,h,k])
    (fun _ _ h => by simp only [inner_smul_left,h]) ?_
  intro i a
  have h := mem_commutant_iff.mp (module_column_compression P Q C D hp hq W hl hy i l) _ hx
  have he := congrArg (fun z : H →L[ℂ] H => ⟪a,z b⟫_ℂ) h
  dsimp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.comp_apply] at he
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right] at he
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hw,
    ← ContinuousLinearMap.adjoint_inner_left (ρ x),← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,hw]
  exact he.symm
end
end Entropy
