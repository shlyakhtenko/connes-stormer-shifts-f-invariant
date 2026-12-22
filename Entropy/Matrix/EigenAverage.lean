import Entropy.Matrix.EigenPinch

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open scoped ComplexConjugate
variable (N : VonNeumannAlgebra H) (v : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
  (hp : ∀ i, projectionAtom P i ∈ stateCentralizer N v)

theorem pinch_fixed (z : H →L[ℂ] H) (hz : z ∈ (partitionAlgebra P).commutant) :
    operatorPinch P z = z := by
  unfold operatorPinch
  have he (i : K) : projectionAtom P i * z * projectionAtom P i = z * projectionAtom P i := by
    rw [mem_commutant_iff.mp hz _ (partition_mem P i),mul_assoc,projection_ortho,if_pos rfl]
  simp only [he,← Finset.mul_sum,projection_total,mul_one]

theorem pinch_in_commutant (z : H →L[ℂ] H) : operatorPinch P z ∈ (partitionAlgebra P).commutant := by
  apply mem_commutant_iff.mpr
  intro y hy
  obtain ⟨Y,rfl⟩ := (finite_representation_closed
    (M := sumAlgebra (fun _ : K => Unit)) (labelHom P) y).mp hy
  change (∑ j, Y j () () • projectionAtom P j) * operatorPinch P z =
    operatorPinch P z * (∑ j, Y j () () • projectionAtom P j)
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,pinch_commutes]

variable {J : Type} [Nonempty J] [Preorder J] [IsDirectedOrder J]
  {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (Q : ∀ j, LabelPartition (I j) (operatorData H))
  (C : VonNeumannAlgebra H)
  (hm : Monotone (fun j => partitionAlgebra (Q j)))
  (hs : sSup (Set.range (fun j => partitionAlgebra (Q j))) = C)
  (hc : C ≤ stateCentralizer N v)

include hm hs hc in
theorem average_eigen (hx : stateEigen N v t x) :
    ∃ z, stateEigen N v t z ∧ z ∈ C.commutant ∧
      ∀ a ∈ N, a ∈ C.commutant → vecForm v (a*z) = vecForm v (a*x) := by
  let F := Ultrafilter.of (atTop : Filter J)
  let X := fun j => operatorPinch (Q j) x
  have hl (j : J) : partitionAlgebra (Q j) ≤ C := by
    rw [← hs]
    exact le_sSup (mem_range_self j)
  have hp' (j : J) (i : I j) := hc (hl j (partition_mem (Q j) i))
  obtain ⟨z,hz⟩ := operator_cluster F X (norm_nonneg x) (fun j => pinch_bound (Q j) x)
  refine ⟨z,weak_eigen N v hz (fun j => pinch_eigen N v (Q j) (hp' j) hx),?_,?_⟩
  · rw [← hs]
    have haux (j : J) (b : H →L[ℂ] H) (hb : b ∈ partitionAlgebra (Q j)) : b*z = z*b := by
      apply weak_commutes hz
      apply (Ultrafilter.of_le (atTop : Filter J))
      filter_upwards [eventually_ge_atTop j] with k hk
      exact mem_commutant_iff.mp (pinch_in_commutant (Q k) x) b (hm hk hb)
    let L := sInf (Set.range (fun j => (partitionAlgebra (Q j)).commutant))
    have hz' : z ∈ L := by
      apply (vn_intersection_iff _ _).mpr
      rintro _ ⟨j,rfl⟩
      exact mem_commutant_iff.mpr (haux j)
    refine (show L ≤ _ from vn_commute_flip ?_) hz'
    apply sSup_le
    rintro _ ⟨j,rfl⟩
    exact vn_commute_flip (sInf_le (mem_range_self j))
  · intro a ha hb
    change ⟪v,a (z v)⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    apply tendsto_nhds_unique (weak_flip hz (a.adjoint v) v)
    refine tendsto_const_nhds.congr (fun j => ?_)
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h := pinch_trace N v (Q j) (hp' j) a ha x hx.1
    rw [pinch_fixed _ a (vn_commute_mono (hl j) hb)] at h
    exact h

end
end Entropy
