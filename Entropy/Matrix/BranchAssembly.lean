import Entropy.Matrix.BranchCost

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A : VonNeumannAlgebra H} (hf : representsFactor A f)

variable (v : H)

theorem partition_commutes : partitionAlgebra P ≤ (partitionAlgebra P).commutant := by
  apply partition_le
  intro i
  apply mem_commutant_iff.mpr
  intro y hy
  obtain ⟨Y,rfl⟩ := (finite_representation_closed
    (M := sumAlgebra (fun _ : K => Unit)) (labelHom P) y).mp hy
  change (∑ j, Y j () () • projectionAtom P j) * projectionAtom P i =
    projectionAtom P i * (∑ j, Y j () () • projectionAtom P j)
  rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [smul_mul_assoc,mul_smul_comm,projection_ortho,projection_ortho]
  by_cases h : i = k
  · subst k; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]

variable (C : VonNeumannAlgebra H) (hc : C ≤ (partitionAlgebra P).commutant)
  (hu : ∀ i k, siteUnit f i k ∈ C)

include hc hu in
theorem branch_assembly (X : K → H →L[ℂ] H) (hx : ∀ i, X i ∈ C) (t : ℝ) :
    siteCost f v t (assemblePartition P X) =
      ∑ i, branchMass P v i * siteCost f (branchVector P v i) t (X i) := by
  let x := assemblePartition P X
  have hm : x ∈ (partitionAlgebra P).commutant :=
    (sup_le hc (partition_commutes P)) (partition_assemble_mem P X hx)
  rw [site_cost_split P f v t _ hm (fun i k => hc (hu i k))]
  apply sum_congr rfl
  intro i _
  have he : x * projectionAtom P i = X i * projectionAtom P i := by
    rw [← mem_commutant_iff.mp hm _ (partition_mem P i)]
    unfold x
    rw [partition_left,
      mem_commutant_iff.mp (hc (hx i)) _ (partition_mem P i)]
  have hs : star x * projectionAtom P i = star (X i) * projectionAtom P i := by
    have h₁ := congrArg star he
    rw [star_mul,star_mul,projection_adjoint,
      mem_commutant_iff.mp ((partitionAlgebra P).commutant.toStarSubalgebra.star_mem' hm) _
        (partition_mem P i),
      mem_commutant_iff.mp (hc (C.toStarSubalgebra.star_mem' (hx i))) _ (partition_mem P i)] at h₁
    exact h₁
  have ha (a b : I) :
      star x (siteUnit f a b (projectionAtom P i v)) =
      star (X i) (siteUnit f a b (projectionAtom P i v)) := by
    rw [← ContinuousLinearMap.mul_apply (siteUnit f a b),
      ← mem_commutant_iff.mp (hc (hu a b)) _ (partition_mem P i),
      ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,hs,
      ContinuousLinearMap.mul_apply]
  trans siteCost f (projectionAtom P i v) t (X i)
  · have hv : x (projectionAtom P i v) = X i (projectionAtom P i v) := by
      rw [← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.mul_apply]
    change siteCost f _ t x = _
    simp only [siteCost,traceEnergy,hv,ha]
  · conv_lhs => rw [branch_scale P v i,site_cost_scale]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_norm,branchMass]

end
end Entropy
