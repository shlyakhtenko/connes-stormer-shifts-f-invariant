import Entropy.Matrix.PartitionRefinement

namespace Entropy
open VonNeumannAlgebra
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H)

def finitePieces : Set (VonNeumannAlgebra H) :=
  {B | B ≤ N ∧ ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (P : LabelPartition I (operatorData H)), B = partitionAlgebra P}

theorem directed_pieces (hc : ∀ x ∈ N, ∀ y ∈ N, Commute x y) :
    DirectedOn (· ≤ ·) (finitePieces N) := by
  rintro _ ⟨hp,I,fi,di,P,rfl⟩ _ ⟨hq,J,fj,dj,Q,rfl⟩
  have h (i j) := hc _ (hp (partition_mem P i)) _ (hq (partition_mem Q j))
  exact ⟨_,⟨sup_le hp hq,I × J,inferInstance,inferInstance,
    commonPartition P Q h,(common_partition_join P Q h).symm⟩,le_sup_left,le_sup_right⟩

def binaryPartition {M : AlgebraData} (p : M) (hp : IsStarProjection p) :
    LabelPartition Bool M where
  atom b := if b then p else 1 - p
  total := by simp [add_sub_cancel]
  ortho := by
    have he : p * p = p := hp.isIdempotentElem
    intro i j
    cases i <;> cases j <;> simp [sub_mul,mul_sub,he]
  adj := by
    intro i
    cases i <;> simp [hp.isSelfAdjoint.star_eq]

theorem projection_piece (p : H →L[ℂ] H) (hp : IsStarProjection p) (hm : p ∈ N) :
    ∃ B ∈ finitePieces N, p ∈ B := by
  let P := binaryPartition (M := operatorData H) p hp
  have h (i) : projectionAtom P i ∈ N := by
    cases i
    · exact N.toStarSubalgebra.sub_mem N.one_mem hm
    · exact hm
  exact ⟨_,⟨partition_le P h,Bool,inferInstance,inferInstance,P,rfl⟩,partition_mem P true⟩

end
end Entropy
