import Entropy.Matrix.VectorLimit
import Entropy.Matrix.BranchInfimum

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type} [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
  (v : H) (hv : ‖v‖ = 1)

theorem branch_average (x : H →L[ℂ] H) (hx : x ∈ (partitionAlgebra P).commutant) :
    ∑ i, branchMass P v i * ‖x (branchVector P v i)‖^2 = ‖x v‖^2 := by
  refine Eq.trans ?_ (branch_total P (x v))
  apply Finset.sum_congr rfl
  intro i _
  change _ = ‖projectionAtom P i (x v)‖^2
  rw [← ContinuousLinearMap.mul_apply,mem_commutant_iff.mp hx _ (partition_mem P i),
    ContinuousLinearMap.mul_apply,branch_scale P v i,map_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_norm,mul_pow]
  rfl

theorem branch_bound (x : H →L[ℂ] H) (hx : x ∈ (partitionAlgebra P).commutant) (i : K) :
    branchMass P v i * ‖x (branchVector P v i)‖^2 ≤ ‖x v‖^2 :=
  (Finset.single_le_sum (f := fun j => branchMass P v j * ‖x (branchVector P v j)‖^2)
    (fun j _ => by unfold branchMass; positivity) (Finset.mem_univ i)).trans_eq
    (branch_average P v x hx)

include hv in
theorem branch_prediction {J : Type} [Nonempty J] [Preorder J] [IsDirectedOrder J]
    [IsCountablyGenerated (atTop : Filter J)] (A : J → VonNeumannAlgebra H) (ha : Monotone A)
    (B : VonNeumannAlgebra H) (hsup : sSup (range A) = B)
    (hc : B ≤ (partitionAlgebra P).commutant) (i : K)
    (y : H →L[ℂ] H) (hy : y ∈ B) (he : y v = projectionAtom P i v) (hs : star y = y) :
    Tendsto (fun j => branchMass P v i * relativeIntegral (branchVector P v i) (A j) (vecForm v))
      atTop (𝓝 (Real.negMulLog (branchMass P v i))) := by
  have hp : 0 ≤ branchMass P v i := sq_nonneg _
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  have hp' : branchMass P v i ≤ 1 := by
    simpa only [branch_unit P v hv i,hv,one_pow,mul_one,ContinuousLinearMap.one_apply] using
      branch_bound P v 1 (partitionAlgebra P).commutant.one_mem i
  have hd : 1 ≤ (branchMass P v i)⁻¹ := (one_le_inv₀ h).mpr hp'
  have hb (x : H →L[ℂ] H) (hx : x ∈ B) :
      ‖x (branchVector P v i)‖^2 ≤ (branchMass P v i)⁻¹ * ‖x v‖^2 :=
    (le_inv_mul_iff₀ h).mpr (branch_bound P v x (hc hx) i)
  have hn : ‖star y v‖^2 = ((branchMass P v i)⁻¹)⁻¹ := by rw [hs,he,inv_inv]; rfl
  have hm : y (branchVector P v i) = branchVector P v i := by
    have hz : projectionAtom P i v ≠ 0 := by
      intro hz
      simp [branchMass,hz] at h
    rw [branchVector,if_neg hz,ContinuousLinearMap.map_smul_of_tower,← ContinuousLinearMap.mul_apply y,
      ← mem_commutant_iff.mp (hc hy) _ (partition_mem P i),ContinuousLinearMap.mul_apply,
      he,← ContinuousLinearMap.mul_apply,projection_ortho,if_pos rfl]
  have hl := vector_limit _ v (branch_unit P v hv i) hv B hd hb A ha hsup y hy hm hn
  simpa [Real.negMulLog,Real.log_inv] using hl.const_mul (branchMass P v i)

end
end Entropy
