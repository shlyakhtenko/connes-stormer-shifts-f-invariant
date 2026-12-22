import Entropy.Matrix.PartitionAlgebra

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A : VonNeumannAlgebra H} (hf : representsFactor A f)

variable (v : H)

def branchMass (k : K) := ‖projectionAtom P k v‖^2

open scoped Classical

def branchVector (k : K) :=
  if projectionAtom P k v = 0 then v else ‖projectionAtom P k v‖⁻¹ • projectionAtom P k v

theorem branch_unit (hv : ‖v‖ = 1) (k : K) : ‖branchVector P v k‖ = 1 := by
  unfold branchVector
  split
  · exact hv
  · next h => rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem branch_scale (k : K) : projectionAtom P k v =
    (↑‖projectionAtom P k v‖ : ℂ) • branchVector P v k := by
  unfold branchVector
  split
  · next h => simp [h]
  · next h =>
      change _ = ‖projectionAtom P k v‖ • (‖projectionAtom P k v‖⁻¹ • projectionAtom P k v)
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

theorem branch_total : ∑ k, branchMass P v k = ‖v‖^2 := by
  have he := congrArg (vecForm v) (projection_total P)
  have hh (k : K) : vecForm v (projectionAtom P k) = (branchMass P v k : ℂ) := by
    have h : star (projectionAtom P k)*projectionAtom P k = projectionAtom P k := by
      rw [projection_adjoint,projection_ortho,if_pos rfl]
    rw [← h]
    simp [vecForm,branchMass,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp only [map_sum,hh] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  refine he.trans ?_
  simp [vecForm,inner_self_eq_norm_sq_to_K]

theorem site_cost_scale (t : ℝ) (x : H →L[ℂ] H) (c : ℂ) :
    siteCost f (c • v) t x = ‖c‖^2 * siteCost f v t x := by
  simp only [siteCost,traceEnergy,map_smul,← smul_sub,norm_smul,mul_pow,← Finset.mul_sum]
  ring

theorem site_cost_split (t : ℝ) (x : H →L[ℂ] H)
    (hx : x ∈ (partitionAlgebra P).commutant)
    (hu : ∀ i k, siteUnit f i k ∈ (partitionAlgebra P).commutant) :
    siteCost f v t x = ∑ b, siteCost f (projectionAtom P b v) t x := by
  have he (b : K) : projectionAtom P b (v-x v) = projectionAtom P b v - x (projectionAtom P b v) := by
    rw [map_sub,← ContinuousLinearMap.mul_apply,mem_commutant_iff.mp hx _
      (partition_mem P b),ContinuousLinearMap.mul_apply]
  have hh (i k : I) (b : K) :
      projectionAtom P b (star x (siteUnit f i k v)) =
      star x (siteUnit f i k (projectionAtom P b v)) := by
    rw [← ContinuousLinearMap.mul_apply,mem_commutant_iff.mp
      ((partitionAlgebra P).commutant.toStarSubalgebra.star_mem' hx) _ (partition_mem P b),
      ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (projectionAtom P b),
      mem_commutant_iff.mp (hu i k) _ (partition_mem P b),ContinuousLinearMap.mul_apply]
  simp only [siteCost,traceEnergy,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    ← he,← hh]
  have hb (w : H) : ∑ b, ‖projectionAtom P b w‖ ^ 2 = ‖w‖ ^ 2 := branch_total P w
  rw [hb]
  congr 3
  rw [Finset.sum_comm (f := fun b i => ∑ k, ‖projectionAtom P b (star x (siteUnit f i k v))‖^2)]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm (f := fun b k => ‖projectionAtom P b (star x (siteUnit f i k v))‖^2)]
  simp only [hb]

end
end Entropy
