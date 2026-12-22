import Entropy.Matrix.ProductCommutant

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {N : VonNeumannAlgebra H} (m : ModularModel (vnData N) H)
  (ha : ∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x)

variable {J : Type} {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (P Q : ∀ j, LabelPartition (I j) (operatorData H))
  (C D : VonNeumannAlgebra H)
  (hp : sSup (Set.range (fun j => partitionAlgebra (P j))) = C)
  (hq : sSup (Set.range (fun j => partitionAlgebra (Q j))) = D)

include hp in
theorem partition_commutant (x : H →L[ℂ] H) :
    x ∈ C.commutant ↔ ∀ j i, projectionAtom (P j) i * x = x * projectionAtom (P j) i := by
  constructor
  · intro h j i
    have hj : partitionAlgebra (P j) ≤ C := by rw [← hp]; exact le_sSup (mem_range_self j)
    exact mem_commutant_iff.mp h _ (hj (partition_mem _ i))
  intro h
  let L := sInf (Set.range (fun j => (partitionAlgebra (P j)).commutant))
  have hx : x ∈ L := by
    apply (vn_intersection_iff _ _).mpr
    rintro _ ⟨j,rfl⟩
    apply mem_commutant_iff.mpr
    intro y hy
    obtain ⟨Y,rfl⟩ := (finite_representation_closed
      (M := sumAlgebra (fun _ : I j => Unit)) (labelHom (P j)) y).mp hy
    change (∑ i, Y i () () • projectionAtom (P j) i) * x =
      x * (∑ i, Y i () () • projectionAtom (P j) i)
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,h]
  refine (show L ≤ C.commutant from vn_commute_flip ?_) hx
  rw [← hp]
  apply sSup_le
  rintro _ ⟨j,rfl⟩
  exact vn_commute_flip (sInf_le (mem_range_self j))

include hp hq in
theorem mirror_partition
    (he : ∀ j i, mirror m (projectionAtom (P j) i) = projectionAtom (Q j) i)
    (x : H →L[ℂ] H) (hx : x ∈ C) : mirror m x ∈ D := by
  rw [← commutant_commutant D,mem_commutant_iff]
  intro y hy
  have h : mirror m y ∈ C.commutant := by
    apply (partition_commutant P C hp _).mpr
    intro j i
    apply (Function.LeftInverse.injective (show Function.LeftInverse (mirror m) (mirror m)
      from mirror_invol m))
    rw [mirror_mul,mirror_mul,mirror_invol,he]
    exact (partition_commutant Q D hq _).mp hy j i
  have hz := congrArg (mirror m) (mem_commutant_iff.mp h x hx)
  rw [mirror_mul,mirror_mul,mirror_invol] at hz
  exact hz.symm

include ha hp hq in
theorem mirror_masa
    (he : ∀ j i, mirror m (projectionAtom (P j) i) = projectionAtom (Q j) i)
    (hc : C ≤ N) (hb : C ≤ C.commutant)
    (hmax : ∀ x ∈ N, x ∈ C.commutant → x ∈ C)
    (hs : ∀ x ∈ N.commutant, mirror m x ∈ N) :
    D = (D ⊔ N).commutant := by
  have h₁ := mirror_partition m P Q C D hp hq he
  have h₂ := mirror_partition m Q P D C hq hp
    (fun j i => by rw [← he,mirror_invol])
  have hin : D ≤ N.commutant := by
    intro x hx
    simpa only [mirror_invol] using mirror_commutes m ha _ (hc (h₂ x hx))
  apply le_antisymm
  · apply vn_commute_flip
    refine sup_le ?_ (vn_commute_flip hin)
    intro x hx
    apply mem_commutant_iff.mpr
    intro y hy
    have h := congrArg (mirror m) (mem_commutant_iff.mp (hb (h₂ x hx)) _ (h₂ y hy))
    rwa [mirror_mul,mirror_mul,mirror_invol,mirror_invol] at h
  intro x hx
  have h : mirror m x ∈ C := by
    apply hmax _ (hs x (vn_commute_mono le_sup_right hx))
    apply mem_commutant_iff.mpr
    intro y hy
    have h := congrArg (mirror m) (mem_commutant_iff.mp (vn_commute_mono le_sup_left hx)
      _ (h₁ y hy))
    rwa [mirror_mul,mirror_mul,mirror_invol] at h
  simpa only [mirror_invol] using h₁ _ h

end
end Entropy
