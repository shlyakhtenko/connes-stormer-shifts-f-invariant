import Entropy.Matrix.WeakEigen

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open scoped ComplexConjugate
variable (N : VonNeumannAlgebra H) (v : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
  (hp : ∀ i, projectionAtom P i ∈ stateCentralizer N v)

def operatorPinch (x : H →L[ℂ] H) := ∑ i, projectionAtom P i * x * projectionAtom P i

theorem pinch_left (x : H →L[ℂ] H) (i : K) :
    projectionAtom P i * operatorPinch P x = projectionAtom P i * x * projectionAtom P i := by
  unfold operatorPinch
  rw [Finset.mul_sum,Finset.sum_eq_single i]
  · rw [← mul_assoc,← mul_assoc,projection_ortho,if_pos rfl]
  · intro j _ h
    rw [← mul_assoc,← mul_assoc,projection_ortho,if_neg (Ne.symm h),zero_mul,zero_mul]
  · simp

theorem pinch_commutes (x : H →L[ℂ] H) (i : K) :
    projectionAtom P i * operatorPinch P x = operatorPinch P x * projectionAtom P i := by
  rw [pinch_left,operatorPinch,Finset.sum_mul,Finset.sum_eq_single i]
  · rw [mul_assoc (_ * x),projection_ortho,if_pos rfl]
  · intro j _ h
    rw [mul_assoc (_ * x),projection_ortho,if_neg h,mul_zero]
  · simp

theorem pinch_bound (x : H →L[ℂ] H) (u : H) :
    ‖operatorPinch P x u‖ ≤ ‖x‖ * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← branch_total P u,← branch_total P (operatorPinch P x u),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold branchMass
  rw [← ContinuousLinearMap.mul_apply,pinch_left,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]
  rw [← mul_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (x.le_opNorm (projectionAtom P i u)) 2)
  rw [← branch_total P (x (projectionAtom P i u))]
  exact Finset.single_le_sum (f := branchMass P (x (projectionAtom P i u)))
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

include hp in
theorem pinch_trace (z : H →L[ℂ] H) (hz : z ∈ N) (a : H →L[ℂ] H) (ha : a ∈ N) :
    vecForm v (operatorPinch P z * a) = vecForm v (z * operatorPinch P a) := by
  rw [operatorPinch,operatorPinch,Finset.sum_mul,Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hi,he⟩ := (stateCentralizer_iff N v _).mp (hp i)
  have ht := he _ (N.mul_mem hz (N.mul_mem hi ha))
  simp only [mul_assoc]
  rw [← mul_assoc (projectionAtom P i) a,← mul_assoc z _ (projectionAtom P i)]
  exact ht

include hp in
theorem pinch_eigen (hx : stateEigen N v t x) : stateEigen N v t (operatorPinch P x) := by
  have h (z : H →L[ℂ] H) (hz : z ∈ N) : operatorPinch P z ∈ N := by
    apply N.toStarSubalgebra.sum_mem
    intro i _
    have hi := ((stateCentralizer_iff N v _).mp (hp i)).1
    exact N.mul_mem (N.mul_mem hi hz) hi
  refine ⟨h x hx.1,fun y hy => ?_⟩
  rw [pinch_trace N v P hp x hx.1 y hy,hx.2 _ (h y hy),pinch_trace N v P hp y hy x hx.1]

end
end Entropy
