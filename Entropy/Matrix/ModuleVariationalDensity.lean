import Entropy.Matrix.PartitionDensity
import Entropy.Matrix.OrbitBlocks
namespace Entropy
open VonNeumannAlgebra Matrix Finset
open scoped InnerProductSpace MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K] [DecidableEq K]

theorem module_partition_state (P : LabelPartition K (operatorData H)) (v : H) (hv : ‖v‖ = 1)
    (g : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) {A : VonNeumannAlgebra H}
    (hg : representsFactor A g) (hc : A ≤ (partitionAlgebra P).commutant) :
    ∃ ρ : Density (I × K), ∀ i j a b, ρ.matrix (i,a) (j,b) =
      if a = b then vecForm v (siteUnit g j i * projectionAtom P a) else 0 := by
  let o := Classical.arbitrary I
  let w := fun p : I × K => (siteUnit g o p.1 * projectionAtom P p.2) v
  let D := (gram ℂ w)ᵀ
  have he (i j : I) (a b : K) : D (i,a) (j,b) =
      if a = b then vecForm v (siteUnit g j i * projectionAtom P a) else 0 := by
    change ⟪(siteUnit g o j * projectionAtom P b) v,(siteUnit g o i * projectionAtom P a) v⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply,star_mul,projection_adjoint,site_unit_star,
      mul_assoc,← mul_assoc (siteUnit g j o),site_unit_mul,if_pos rfl,← mul_assoc,
      mem_commutant_iff.mp (hc (unit_mem_factor g hg j i)) _ (partition_mem P b),
      mul_assoc,projection_ortho]
    by_cases h : a = b
    · subst b; rw [if_pos rfl,if_pos rfl]; rfl
    rw [if_neg (Ne.symm h),if_neg h,mul_zero,ContinuousLinearMap.zero_apply,inner_zero_right]
  refine ⟨⟨D,(posSemidef_gram ℂ w).transpose,?_⟩,he⟩
  rw [Matrix.trace,Fintype.sum_prod_type]
  simp only [diag_apply,he,if_true,← map_sum,← Finset.mul_sum,projection_total,mul_one,
    site_unit_sum,vecForm_one v hv]
end
end Entropy
