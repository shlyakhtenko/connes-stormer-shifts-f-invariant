import Entropy.Matrix.BranchInfimum

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open scoped Kronecker
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hg : representsFactor N g)
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hj : representsFactor (A ⊔ N) j) (ht : ∀ X Y, j (X ⊗ₖ Y) = f X * g Y)
  (v : H) (hv : ‖v‖ = 1)

variable (h : A ≤ N.commutant)


def matrixPartition (B : VonNeumannAlgebra H) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (P : LabelPartition K (operatorData H))
    (C : VonNeumannAlgebra H), matrixFactor C ∧ C ≤ (partitionAlgebra P).commutant ∧
      B = C ⊔ partitionAlgebra P

def partitionLimit (B : VonNeumannAlgebra H) : Prop :=
  ∃ D : Set (VonNeumannAlgebra H), D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
    (∀ C ∈ D, matrixPartition C) ∧ sSup D = B

include hf hg hj hv h in
theorem partition_chain (B : VonNeumannAlgebra H) (hm : matrixPartition B)
    (hc : A ⊔ N ≤ B.commutant) :
    traceConditional j v (A ⊔ N) B =
      traceConditional g v N B + traceConditional f v A (N ⊔ B) := by
  obtain ⟨K,fk,dk,P,C,hC,hP,rfl⟩ := hm
  have hh : A ⊔ N ≤ C.commutant := hc.trans (vn_commute_mono le_sup_left)
  have hp : A ⊔ N ≤ (partitionAlgebra P).commutant :=
    hc.trans (vn_commute_mono le_sup_right)
  have hm₁ := join_matrix_factor (join_matrix_factor
    (show matrixFactor A from ⟨I,inferInstance,inferInstance,inferInstance,f,hf⟩)
    (show matrixFactor N from ⟨J,inferInstance,inferInstance,inferInstance,g,hg⟩) h) hC hh
  have hm₂ := join_matrix_factor (show matrixFactor N from ⟨J,inferInstance,inferInstance,inferInstance,g,hg⟩)
    hC (le_sup_right.trans hh)
  have hm₃ : matrixFactor (A ⊔ (N ⊔ C)) := by rw [← sup_assoc]; exact hm₁
  have hp₃ : A ⊔ (N ⊔ C) ≤ (partitionAlgebra P).commutant := by
    rw [← sup_assoc]; exact sup_le hp hP
  rw [branch_conditional P j hj v hv hm₁ (sup_le hp hP),
    branch_conditional P g hg v hv hm₂ (sup_le (le_sup_right.trans hp) hP),
    ← sup_assoc N C (partitionAlgebra P),branch_conditional P f hf v hv hm₃ hp₃,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [matrix_chain f hf g hg j hj _ (branch_unit P v hv i) h C hC hh,mul_add]

include hf hg hj hv h in
theorem partition_limit_chain (B : VonNeumannAlgebra H) (hm : partitionLimit B)
    (hc : A ⊔ N ≤ B.commutant) :
    traceConditional j v (A ⊔ N) B =
      traceConditional g v N B + traceConditional f v A (N ⊔ B) := by
  obtain ⟨D,hne,hd,hm,rfl⟩ := hm
  have h₁ := directed_conditional j v D hne hd hv (A ⊔ N)
  have h₂ := directed_add_glb hd (directed_conditional g v D hne hd hv N)
    (directed_join_glb f v hv D hne hd A N)
    (fun _ _ hle => trace_conditional_anti g v hv N hle)
    (fun _ _ hle => trace_conditional_anti f v hv A (sup_le_sup le_rfl hle))
  refine h₁.unique ?_
  have he : Set.EqOn (traceConditional j v (A ⊔ N))
      (fun C => traceConditional g v N C + traceConditional f v A (N ⊔ C)) D :=
    fun C hC => partition_chain f hf g hg j hj v hv h C (hm C hC)
      (hc.trans (vn_commute_mono (le_sSup hC)))
  rw [Set.image_congr he]
  exact h₂


end
end Entropy
