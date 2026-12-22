import Entropy.Matrix.DomainJoint
import Entropy.Matrix.ClassicalBound
namespace Entropy
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {I K L : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] [Nonempty K] [Fintype L] [DecidableEq L] [Nonempty L]
  (p : VectorPairing M H) (x : Channel (fullMatrix L) M)
  (u : Channel (fullMatrix I) M) (v : Channel (fullMatrix K) M)
  (w : Channel (fullMatrix (I × K)) M)
  (hw : ∀ i j, w (single i j 1) = u (single i.1 j.1 1) * v (single i.2 j.2 1))

theorem domain_one [Subsingleton I] (i : I) : u (single i i 1) = 1 := by
  letI : Unique I := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
  have h := Matrix.sum_single_one (m := I) (α := ℂ)
  rw [Fintype.sum_unique] at h
  exact (congrArg u h).trans u.unital

include hw in
theorem domain_drop_z [Subsingleton K] :
    vonEntropy (jointDensity p x w) = vonEntropy (jointDensity p x u) := by
  letI : Unique K := ⟨⟨Classical.arbitrary K⟩,fun _ => Subsingleton.elim _ _⟩
  rw [← relabel_entropy (Equiv.prodCongr (Equiv.refl L) (Equiv.prodUnique I K).symm)]
  apply congrArg vonEntropy
  apply density_ext
  ext i j
  change p.form (x (single j.1 i.1 1)) (w (single (i.2,default) (j.2,default) 1)) = _
  rw [hw,domain_one,mul_one]
  rfl

include hw in
theorem domain_drop_y [Subsingleton I] :
    vonEntropy (jointDensity p x w) = vonEntropy (jointDensity p x v) := by
  letI : Unique I := ⟨⟨Classical.arbitrary I⟩,fun _ => Subsingleton.elim _ _⟩
  let e := (Equiv.prodUnique K I).symm.trans (Equiv.prodComm K I)
  rw [← relabel_entropy (Equiv.prodCongr (Equiv.refl L) e)]
  apply congrArg vonEntropy
  apply density_ext
  ext i j
  change p.form (x (single j.1 i.1 1)) (w (single (default,i.2) (default,j.2) 1)) = _
  rw [hw,domain_one,one_mul]
  rfl

include hw in
theorem domain_classical_bound (hz : ∀ i j, i ≠ j → v (single i j 1) = 0) :
    vonEntropy (jointDensity p x u) ≤ vonEntropy (jointDensity p x w) := by
  let e := (Equiv.prodComm K (L × I)).trans (Equiv.prodAssoc L I K)
  let ρ := relabel e (jointDensity p x w)
  have h := classical_conditional_nonneg ρ (by
    intro i k hik j l
    change p.form (x (single l.1 j.1 1)) (w (single (j.2,i) (l.2,k) 1)) = 0
    rw [hw,hz i k hik,mul_zero,map_zero])
  have hm : marginalB ρ = jointDensity p x u := by
    apply density_ext
    ext i j
    rw [marginalB_entry]
    change ∑ k, p.form (x (single j.1 i.1 1)) (w (single (i.2,k) (j.2,k) 1)) = _
    simp only [hw,← map_sum,← Finset.mul_sum,Matrix.sum_single_one,v.unital,mul_one]
    rfl
  unfold conditionalEntropy at h
  rw [hm,relabel_entropy] at h
  exact sub_nonneg.mp h
theorem domain_site_entry (i j : I) :
    (marginalA (jointDensity p u u)).matrix i j = p.form (u (single j i 1)) 1 := by
  simpa [trace_mul_single] using pairing_left p u u (single j i 1)

include hw in
theorem domain_independent (hi : ∀ i j k l,
    p.form (u (single i j 1) * v (single k l 1)) 1 =
      p.form (u (single i j 1)) 1 * p.form (v (single k l 1)) 1) :
    matrixSiteEntropy p w = matrixSiteEntropy p u + matrixSiteEntropy p v := by
  unfold matrixSiteEntropy
  rw [← entropy_product]
  apply congrArg vonEntropy
  apply density_ext
  ext i j
  rw [domain_site_entry,hw,hi]
  exact congrArg₂ (· * ·) (domain_site_entry p u _ _).symm (domain_site_entry p v _ _).symm

include hw in
theorem domain_factor (hi : ∀ i j k l a b,
    p.form (x (single i j 1)) (u (single k l 1) * v (single a b 1)) =
      p.form (x (single i j 1)) (u (single k l 1)) * p.form (v (single a b 1)) 1)
    (hz : ∀ i j, v (single i j 1) = v (single j i 1)) :
    vonEntropy (jointDensity p x w) = vonEntropy (jointDensity p x u) + matrixSiteEntropy p v := by
  unfold matrixSiteEntropy
  rw [← entropy_product,← relabel_entropy (Equiv.prodAssoc L I K)]
  apply congrArg vonEntropy
  apply density_ext
  ext i j
  change p.form (x (single j.1.1 i.1.1 1)) (w (single (i.1.2,i.2) (j.1.2,j.2) 1)) = _
  rw [hw,hi,hz i.2 j.2]
  exact congrArg (fun z => p.form (x (single j.1.1 i.1.1 1)) (u (single i.1.2 j.1.2 1)) * z)
    (domain_site_entry p v _ _).symm
end
end Entropy
