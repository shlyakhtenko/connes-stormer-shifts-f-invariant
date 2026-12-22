import Entropy.Matrix.CenterPair

namespace Entropy
open Finset VonNeumannAlgebra
noncomputable section
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (P : LabelPartition I (operatorData H)) (Q : LabelPartition J (operatorData H))
  (hc : ∀ i j, Commute (projectionAtom P i) (projectionAtom Q j))

def commonPartition (hc : ∀ i j, Commute (projectionAtom P i) (projectionAtom Q j)) : LabelPartition (I × J) (operatorData H) where
  atom a := projectionAtom P a.1 * projectionAtom Q a.2
  total := by
    change ∑ a : I × J, projectionAtom P a.1 * projectionAtom Q a.2 = 1
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, projection_total]
  ortho := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    change projectionAtom P i * projectionAtom Q j * (projectionAtom P k * projectionAtom Q l) =
      if (i,j) = (k,l) then projectionAtom P k * projectionAtom Q l else 0
    rw [mul_assoc,← mul_assoc (projectionAtom Q j),(hc k j).symm.eq,
      mul_assoc,← mul_assoc,projection_ortho,projection_ortho]
    by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi,hj]
  adj := fun a => (star_mul (projectionAtom P a.1) (projectionAtom Q a.2)).trans
    (by rw [projection_adjoint,projection_adjoint]; exact (hc _ _).symm.eq)

include hc in
theorem common_partition_join :
    partitionAlgebra (commonPartition P Q hc) = partitionAlgebra P ⊔ partitionAlgebra Q := by
  let U := commonPartition P Q hc
  have he (i j) : projectionAtom U (i,j) = projectionAtom P i * projectionAtom Q j := rfl
  have hl (i) : projectionAtom P i ∈ partitionAlgebra U := by
    have hh : ∑ j, projectionAtom U (i,j) = projectionAtom P i := by
      simp only [he,← mul_sum,projection_total,mul_one]
    exact hh ▸ (partitionAlgebra U).toStarSubalgebra.sum_mem
      (t := univ) (fun j _ => partition_mem U (i,j))
  have hr (j) : projectionAtom Q j ∈ partitionAlgebra U := by
    have hh : ∑ i, projectionAtom U (i,j) = projectionAtom Q j := by
      simp only [he,← sum_mul,projection_total,one_mul]
    exact hh ▸ (partitionAlgebra U).toStarSubalgebra.sum_mem
      (t := univ) (fun i _ => partition_mem U (i,j))
  exact le_antisymm (partition_le U (fun a =>
    (partitionAlgebra P ⊔ partitionAlgebra Q).mul_mem
      ((show partitionAlgebra P ≤ partitionAlgebra P ⊔ partitionAlgebra Q from le_sup_left)
        (partition_mem P a.1))
      ((show partitionAlgebra Q ≤ partitionAlgebra P ⊔ partitionAlgebra Q from le_sup_right)
        (partition_mem Q a.2)))) (sup_le (partition_le P hl) (partition_le Q hr))

end
end Entropy
