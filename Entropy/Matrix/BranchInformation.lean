import Entropy.Matrix.BranchPrediction
import Entropy.Matrix.FactorEntropy
import Entropy.Matrix.MatrixReference
import Entropy.Matrix.ReferenceIntegral

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type} [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
  (v : H) (hv : ‖v‖ = 1)

include hv in
theorem vector_self_integral (A : VonNeumannAlgebra H) :
    relativeIntegral v A (vecForm v) = 0 := by
  unfold relativeIntegral
  have he : relativeKernel v A (vecForm v) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun _ => 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    obtain ⟨h₁,h₂⟩ := vector_bounds v v hv hv A (le_refl 1) (fun x _ => by simp) s hs
    exact le_antisymm (by simpa [logBound] using h₂) h₁
  rw [integral_congr_ae he]
  simp

open Unitary
variable [Nontrivial H]

set_option maxHeartbeats 1000000 in
include hv in
theorem branch_information (A : VonNeumannAlgebra H) (hm : matrixFactor A)
    (hc : A ≤ (partitionAlgebra P).commutant) :
    ∑ k, branchMass P v k * relativeIntegral (branchVector P v k) A (vecForm v) =
      factorEntropy v A ⊥ - factorEntropy v A (partitionAlgebra P) := by
  obtain ⟨I,fi,di,ni,f,hf⟩ := hm
  let D := vectorDensity f v hv
  let U := eigenRotation D
  let e := (conjStarAlgAut ℂ (Matrix I I ℂ) U).symm
  let g := rechart f e
  have hg := rechart_factor f hf e
  have he (i j : I) : vecForm v (siteUnit g i j) =
      if i = j then (weights D i : ℂ) else 0 := rotated_unit f v hv i j
  have hw : siteMass g v = weights D := by
    funext i
    apply Complex.ofReal_injective
    rw [← mass_form,he,if_pos rfl]
  have hq : ∀ i, 0 ≤ weights D i := by rw [← hw]; exact fun _ => sq_nonneg _
  have hu (i : I) := hc (unit_mem_factor g hg i i)
  have hs (k : K) (i : I) (h : 0 < siteMass g (branchVector P v k) i) :
      0 < weights D i := by
    rw [← hw]
    by_cases hz : projectionAtom P k v = 0
    · simpa [branchVector,hz] using h
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)) h)
      (branch_bound P v _ (hu i) k)
  have hr (k : K) := matrix_reference g hg _ (branch_unit P v hv k) (vecForm v)
    (weights D) hq (hs k) he
  have ht := matrix_reference g hg v hv (vecForm v) (weights D) hq
    (fun i h => by rwa [← hw]) he
  rw [vector_self_integral v hv] at ht
  have ha (i : I) :
      ∑ k, branchMass P v k * siteMass g (branchVector P v k) i = siteMass g v i :=
    branch_average P v _ (hu i)
  have hb : A ≤ (⊥ : VonNeumannAlgebra H).commutant := vn_commute_flip bot_le
  have hj := branch_conditional P g hg v hv (L := ⊥)
    (by rw [sup_bot_eq]; exact ⟨I,fi,di,ni,f,hf⟩) (by simpa using hc)
  rw [bot_sup_eq] at hj
  rw [factor_entropy_eq g hg v hv hb,factor_entropy_eq g hg v hv hc,hj]
  simp only [hr,traceConditional,sup_bot_eq,mul_sub,Finset.sum_sub_distrib]
  have hx :
      (∑ k, branchMass P v k * ∑ i, siteMass g (branchVector P v k) i * Real.log (weights D i)) =
        ∑ i, siteMass g v i * Real.log (weights D i) := by
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,ha]
  rw [hx]
  linarith

end
end Entropy
