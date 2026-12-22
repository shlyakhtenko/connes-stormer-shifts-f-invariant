import Entropy.Matrix.BranchAssembly

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A : VonNeumannAlgebra H} (hf : representsFactor A f)

variable (v : H)

variable (C : VonNeumannAlgebra H) (hm : matrixFactor C) (hc : C ≤ (partitionAlgebra P).commutant)
  (hu : ∀ i k, siteUnit f i k ∈ C) (hv : ‖v‖ = 1)

include hm hc hu hv in
theorem branch_inf {t : ℝ} (ht : 0 ≤ t) :
    siteInf f v (C ⊔ partitionAlgebra P) t =
      ∑ i, branchMass P v i * siteInf f (branchVector P v i) C t := by
  have hp (i : K) : 0 ≤ branchMass P v i := sq_nonneg _
  apply le_antisymm
  · by_contra! he
    let c := siteInf f v (C ⊔ partitionAlgebra P) t
    let r := ∑ i, branchMass P v i * siteInf f (branchVector P v i) C t
    let ε := (c-r)/2
    have he' : r < c := he
    have hε : 0 < ε := by unfold ε; linarith
    have ha (i : K) : ∃ x ∈ C, siteCost f (branchVector P v i) t x ≤
        siteInf f (branchVector P v i) C t + ε := by
      by_contra! hh
      have hh' := le_site_inf f (branchVector P v i) C (t := t)
        (fun x hx => (hh x hx).le)
      linarith
    choose X hx hX using ha
    have h₁ := site_inf_le f v _ ht _ (partition_assemble_mem P X hx)
    rw [branch_assembly P f v C hc hu X hx t] at h₁
    have h₂ := h₁.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hX i) (hp i))
    simp only [mul_add,sum_add_distrib,← Finset.sum_mul,branch_total,hv,one_pow,one_mul] at h₂
    change c ≤ r + (c-r)/2 at h₂
    linarith
  · apply le_site_inf
    intro x hx
    obtain ⟨J,fj,dj,nj,g,hg⟩ := hm
    obtain ⟨X,hX,rfl⟩ := partition_decomposition P g hg hc x hx
    rw [branch_assembly P f v C hc hu X hX t]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (site_inf_le f _ C ht _ (hX i)) (hp i)

include hm hc hu hv in
theorem branch_kernel (s : ℝ) :
    siteKernel f v (C ⊔ partitionAlgebra P) s =
      ∑ i, branchMass P v i * siteKernel f (branchVector P v i) C s := by
  simp only [siteKernel,branch_inf P f v C hm hc hu hv (le_max_right _ _),
    ← mul_div_assoc,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    branch_total,hv,one_pow,one_mul]

include hm hc hu hv in
theorem branch_divergence [Nonempty I] :
    siteDivergence f v (C ⊔ partitionAlgebra P) =
      ∑ i, branchMass P v i * siteDivergence f (branchVector P v i) C := by
  unfold siteDivergence
  simp_rw [branch_kernel P f v C hm hc hu hv]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ =>
    (kernel_integrable f _ C (branch_unit P v hv i)).const_mul (branchMass P v i))]
  simp only [MeasureTheory.integral_const_mul]

include hf hv in
theorem branch_conditional [Nonempty I] {L : VonNeumannAlgebra H}
    (hm' : matrixFactor (A ⊔ L)) (hc' : A ⊔ L ≤ (partitionAlgebra P).commutant) :
    traceConditional f v A (L ⊔ partitionAlgebra P) =
      ∑ i, branchMass P v i * traceConditional f (branchVector P v i) A L := by
  have h₁ (i k : I) : siteUnit f i k ∈ A ⊔ L :=
    (show A ≤ A ⊔ L from le_sup_left) (unit_mem_factor f hf i k)
  simp only [traceConditional,← sup_assoc,branch_divergence P f v _ hm' hc' h₁ hv,
    mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,branch_total,hv,one_pow,one_mul]

end
end Entropy
