import Entropy.Matrix.ClassicalBlocks
import Entropy.Matrix.PartitionUpper

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type} [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
  (v : H) (hv : ‖v‖ = 1)

open Matrix
theorem branch_form (a : K) (x : H →L[ℂ] H) (hx : x ∈ (partitionAlgebra P).commutant) :
    vecForm v (x * projectionAtom P a) =
      (branchMass P v a : ℂ) * vecForm (branchVector P v a) x := by
  let y := projectionAtom P a
  have he : star y * (x * y) = x * y := by
    unfold y
    rw [projection_adjoint,← mul_assoc,mem_commutant_iff.mp hx _ (partition_mem P a),
      mul_assoc,projection_ortho,if_pos rfl]
  change ⟪v,(x * y) v⟫_ℂ = _
  rw [← he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.mul_apply]
  unfold y
  rw [branch_scale P v a,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  simp only [branchMass,Complex.ofReal_mul,pow_two,mul_assoc]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial H]
  (g : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) {A : VonNeumannAlgebra H}
  (hg : representsFactor A g) (hc : A ≤ (partitionAlgebra P).commutant)

include hv hg hc in
theorem partition_density (ρ : Density (I × K))
    (he : ∀ i j a b, ρ.matrix (i,a) (j,b) =
      if a = b then vecForm v (siteUnit g j i * projectionAtom P a) else 0) :
    vonEntropy ρ = spectralSum (branchMass P v) + factorEntropy v A (partitionAlgebra P) := by
  let σ := fun a => vectorDensity g _ (branch_unit P v hv a)
  have h (i j : I) (a b : K) : ρ.matrix (i,a) (j,b) =
      if a = b then (branchMass P v a : ℂ) * (σ a).matrix i j else 0 := by
    rw [he,branch_form P v a _ (hc (unit_mem_factor g hg j i))]
    rfl
  have hj := branch_conditional P g hg v hv (L := ⊥)
    (by rw [sup_bot_eq]; exact ⟨I,inferInstance,inferInstance,inferInstance,g,hg⟩)
    (by simpa using hc)
  rw [bot_sup_eq] at hj
  rw [classical_blocks ρ _ σ h,factor_entropy_eq g hg v hv hc,hj]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [traceConditional,sup_bot_eq,matrix_divergence g hg _ (branch_unit P v hv a),sub_sub_cancel]

end
end Entropy
