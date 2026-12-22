import Entropy.Matrix.ModuleVariationalLabels
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {J : Type} {I : J → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
  (N : VonNeumannAlgebra H)
  (ρ : N.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
  (P : ∀ k, LabelPartition (I k) (operatorData H))
  (hP : ∀ k, partitionAlgebra (P k) ≤ N)
  (C : VonNeumannAlgebra H)
  (hp : sSup (range (fun k => partitionAlgebra (P k))) = C)
  {α : Type} (W : α → H →L[ℂ] K)
  (hd : DenseRange (inducedSum N W 1))
  (hw : ∀ (x : N.toStarSubalgebra) i a, ρ x (W i a) = W i (x.val a))

include hw hd in
theorem module_lift_refines [Preorder J] (hm : Monotone (fun k => partitionAlgebra (P k))) :
    Monotone (fun k => partitionAlgebra (moduleLiftPartition N ρ (P k) (hP k))) := by
  intro l k hl
  apply partition_le
  intro i
  let p := fun _ : Unit => P k
  let q := fun _ : Unit => moduleLiftPartition N ρ (P k) (hP k)
  have h₁ : sSup (range (fun u => partitionAlgebra (p u))) = partitionAlgebra (P k) := by
    simp [p]
  have h₂ : sSup (range (fun u => partitionAlgebra (q u))) = partitionAlgebra (q ()) := by
    simp [q]
  exact module_column_image N ρ p q _ _ h₁ h₂ W hd hw
    (fun _ r => hw ⟨_,hP k (partition_mem _ r)⟩)
    ⟨_,hP l (partition_mem _ i)⟩ (hm hl (partition_mem _ i))

include hp in
include hw hd in
theorem module_lift_maximal
    (hinj : Function.Injective ρ)
    (hmax : ∀ a ∈ N, a ∈ C.commutant → a ∈ C) :
    let Q := fun k => moduleLiftPartition N ρ (P k) (hP k)
    let D := sSup (range (fun k => partitionAlgebra (Q k)))
    ∀ x : N.toStarSubalgebra, ρ x ∈ D.commutant → ρ x ∈ D := by
  intro Q D x hx
  have h (k) (r : I k) (i) (a : H) :
      projectionAtom (Q k) r (W i a) = W i (projectionAtom (P k) r a) :=
    hw ⟨_,hP k (partition_mem _ r)⟩ i a
  apply module_column_image N ρ P Q C D hp rfl W hd hw h
  apply hmax _ x.property
  apply (partition_commutant P C hp _).mpr
  intro k r
  let a : N.toStarSubalgebra := ⟨_,hP k (partition_mem (P k) r)⟩
  have he : ρ a * ρ x = ρ x * ρ a := (partition_commutant Q D rfl _).mp hx k r
  rw [← map_mul,← map_mul] at he
  exact congrArg (fun z : N.toStarSubalgebra => z.val) (hinj he)

include hp in
theorem module_lift_abelian (hab : C ≤ C.commutant) :
    let Q := fun k => moduleLiftPartition N ρ (P k) (hP k)
    let D := sSup (range (fun k => partitionAlgebra (Q k)))
    D ≤ D.commutant := by
  intro Q D
  apply sSup_le
  rintro _ ⟨k,rfl⟩
  apply partition_le
  intro r
  apply (partition_commutant Q D rfl _).mpr
  intro l s
  let a : N.toStarSubalgebra := ⟨_,hP k (partition_mem (P k) r)⟩
  let b : N.toStarSubalgebra := ⟨_,hP l (partition_mem (P l) s)⟩
  have h : partitionAlgebra (P k) ≤ C := by rw [← hp]; exact le_sSup (mem_range_self k)
  have hh : b*a = a*b := Subtype.ext
    ((partition_commutant P C hp _).mp (hab (h (partition_mem _ r))) l s)
  change ρ b * ρ a = ρ a * ρ b
  rw [← map_mul,← map_mul,hh]
end
end Entropy
