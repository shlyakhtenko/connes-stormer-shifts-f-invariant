import Entropy.Matrix.DirectedMatrixChain
import Entropy.Matrix.Partition

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A : VonNeumannAlgebra H} (hf : representsFactor A f)

def projectionAtom (i : K) : H →L[ℂ] H := P.atom i
theorem projection_total : ∑ i, projectionAtom P i = 1 := P.total
theorem projection_ortho (i j : K) :
    projectionAtom P i * projectionAtom P j = if i = j then projectionAtom P j else 0 := P.ortho i j
theorem projection_adjoint (i : K) : star (projectionAtom P i) = projectionAtom P i := P.adj i

def partitionAlgebra := normalClosure (M := sumAlgebra (fun _ : K => Unit)) (labelHom P)

theorem partition_mem (i : K) : projectionAtom P i ∈ partitionAlgebra P := by
  let X : (sumAlgebra (fun _ : K => Unit)).carrier :=
    fun j => if j = i then 1 else 0
  have he : labelHom P X = projectionAtom P i := by
    change ∑ j, X j () () • projectionAtom P j = _
    rw [sum_eq_single i]
    · simp [X]
    · intro j _ h; simp [X,h]
    · simp
  rw [← he]
  exact normalClosure_contains (M := sumAlgebra (fun _ : K => Unit)) _ _

theorem partition_le {B : VonNeumannAlgebra H} (h : ∀ i, projectionAtom P i ∈ B) :
    partitionAlgebra P ≤ B := by
  intro x hx
  obtain ⟨X,rfl⟩ := (finite_representation_closed
    (M := sumAlgebra (fun _ : K => Unit)) (labelHom P) x).mp hx
  exact B.toStarSubalgebra.sum_mem fun i _ => B.toStarSubalgebra.smul_mem (h i) (X i () ())

def assemblePartition (x : K → H →L[ℂ] H) : H →L[ℂ] H := ∑ i, projectionAtom P i * x i

theorem partition_left (x : K → H →L[ℂ] H) (i : K) :
    projectionAtom P i * assemblePartition P x = projectionAtom P i * x i := by
  unfold assemblePartition
  rw [Finset.mul_sum,sum_eq_single i]
  · rw [← mul_assoc,projection_ortho,if_pos rfl]
  · intro j _ h; rw [← mul_assoc,projection_ortho,if_neg (Ne.symm h),zero_mul]
  · simp

variable (hc : A ≤ (partitionAlgebra P).commutant)

def partitionRep (hf : representsFactor A f) (hc : A ≤ (partitionAlgebra P).commutant) :
    (sumAlgebra (fun _ : K => I)).carrier →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun X := assemblePartition P (fun i => f (X i))
  map_zero' := by
    change (∑ i, projectionAtom P i * f 0) = 0
    simp
  map_one' := by
    change (∑ i, projectionAtom P i * f 1) = 1
    simp [projection_total P]
  map_add' := by intros; simp [assemblePartition,mul_add,sum_add_distrib]
  map_mul' X Y := by
    change (∑ i, projectionAtom P i * f (X i * Y i)) =
      (∑ i, projectionAtom P i * f (X i)) * assemblePartition P (fun i => f (Y i))
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    have hh := mem_commutant_iff.mp (hc ((hf _).mpr ⟨X i,rfl⟩)) _ (partition_mem P i)
    rw [hh,mul_assoc,partition_left,← mul_assoc,← hh,map_mul,mul_assoc]
  commutes' := by
    intro c
    change (∑ i : K, projectionAtom P i * f (algebraMap ℂ (Matrix I I ℂ) c)) = _
    simp only [AlgHomClass.commutes,← Finset.sum_mul,projection_total P,one_mul]
  map_star' X := by
    change (∑ i, projectionAtom P i * f (star (X i))) = star (∑ i, projectionAtom P i * f (X i))
    rw [star_sum]
    apply sum_congr rfl
    intro i _
    rw [star_mul,projection_adjoint,← map_star]
    exact mem_commutant_iff.mp (hc ((hf _).mpr ⟨_,rfl⟩)) _ (partition_mem P i)

theorem partition_assemble_mem (x : K → H →L[ℂ] H) (hx : ∀ i, x i ∈ A) :
    assemblePartition P x ∈ A ⊔ partitionAlgebra P :=
  (A ⊔ partitionAlgebra P).toStarSubalgebra.sum_mem fun i _ =>
    (A ⊔ partitionAlgebra P).mul_mem
      ((show partitionAlgebra P ≤ A ⊔ partitionAlgebra P from le_sup_right) (partition_mem P i))
      ((show A ≤ A ⊔ partitionAlgebra P from le_sup_left) (hx i))

include hf hc in
theorem partition_decomposition (x : H →L[ℂ] H) (hx : x ∈ A ⊔ partitionAlgebra P) :
    ∃ X : K → H →L[ℂ] H, (∀ i, X i ∈ A) ∧ assemblePartition P X = x := by
  let π := partitionRep P f hf hc
  let B := normalClosure (M := sumAlgebra (fun _ : K => I)) π
  have hb : A ⊔ partitionAlgebra P ≤ B := by
    apply sup_le
    · intro y hy
      obtain ⟨Y,rfl⟩ := (hf _).mp hy
      have hi := normalClosure_contains (M := sumAlgebra (fun _ : K => I)) π (fun _ => Y)
      change (∑ i, projectionAtom P i * f Y) ∈ B at hi
      rwa [← Finset.sum_mul,projection_total P,one_mul] at hi
    · apply partition_le
      intro i
      let Y : K → Matrix I I ℂ := fun k => if k = i then 1 else 0
      have hi := normalClosure_contains (M := sumAlgebra (fun _ : K => I)) π Y
      change (∑ k, projectionAtom P k * f (Y k)) ∈ B at hi
      rw [sum_eq_single i] at hi
      · simpa [Y] using hi
      · intro k _ hk; simp [Y,hk]
      · simp
  obtain ⟨X,rfl⟩ := (finite_representation_closed (M := sumAlgebra (fun _ : K => I)) π x).mp (hb hx)
  exact ⟨fun i => f (X i),fun i => (hf _).mpr ⟨_,rfl⟩,rfl⟩

end
end Entropy
