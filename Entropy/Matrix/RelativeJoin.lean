import Entropy.Matrix.SiteEntries

namespace Entropy
open Matrix Finset VonNeumannAlgebra
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)

include hf in
theorem unit_mem_factor (i j : I) : siteUnit f i j ∈ A := (hf _).mpr ⟨_,rfl⟩

include hf in
theorem entry_mem_commutant (i j : I) (x : H →L[ℂ] H) : siteEntry f i j x ∈ A.commutant := by
  apply mem_commutant_iff.mpr
  intro y hy
  obtain ⟨Y,rfl⟩ := (hf _).mp hy
  suffices h : Commute (f Y) (siteEntry f i j x) from h.eq
  clear hy
  induction Y using Matrix.induction_on' with
  | h_zero => rw [map_zero]; exact Commute.zero_left _
  | h_add a b ha hb => rw [map_add]; exact ha.add_left hb
  | h_std_basis a b z =>
    have he : single a b z = z • single a b (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul]
    exact (site_entry_commutes f a b i j x).smul_left _

theorem entry_inside (h : ∀ a b, siteUnit f a b ∈ N)
    (i j : I) (x : H →L[ℂ] H) (hx : x ∈ N) : siteEntry f i j x ∈ N := by
  apply N.toStarSubalgebra.sum_mem
  intro k _
  exact N.mul_mem (N.mul_mem (h k i) hx) (h j k)

theorem reconstruct_inside (h : ∀ a b, siteUnit f a b ∈ N)
    (x : H →L[ℂ] H) (hx : ∀ i j, siteEntry f i j x ∈ N) : x ∈ N := by
  rw [← site_reconstruct f x]
  apply N.toStarSubalgebra.sum_mem
  intro i _
  apply N.toStarSubalgebra.sum_mem
  intro j _
  exact N.mul_mem (h i j) (hx i j)

theorem vn_inf_mem {x : H →L[ℂ] H} (ha : x ∈ A) (hb : x ∈ N) : x ∈ A ⊓ N := by
  apply (vn_intersection_iff {A,N} x).mpr
  intro B hB
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hB
  rcases hB with rfl|rfl
  · exact ha
  · exact hb

include hf in
theorem relative_commutant_join (h : A ≤ N.commutant) :
    N.commutant = A ⊔ (A ⊔ N).commutant := by
  apply le_antisymm _ (sup_le h (vn_commute_mono le_sup_right))
  intro x hx
  refine reconstruct_inside f (fun i j => (show A ≤ A ⊔ (A ⊔ N).commutant from le_sup_left)
    (unit_mem_factor f hf i j)) x ?_
  intro i j
  have ha := entry_mem_commutant f hf i j x
  have hn := entry_inside f (fun a b => h (unit_mem_factor f hf a b)) i j x hx
  have he : (A ⊔ N).commutant = A.commutant ⊓ N.commutant := by
    apply le_antisymm (le_inf (vn_commute_mono le_sup_left) (vn_commute_mono le_sup_right))
    exact vn_commute_flip (sup_le (vn_commute_flip inf_le_left) (vn_commute_flip inf_le_right))
  have hu : siteEntry f i j x ∈ (A ⊔ N).commutant := by
    rw [he]
    exact vn_inf_mem ha hn
  exact (show (A ⊔ N).commutant ≤ A ⊔ (A ⊔ N).commutant from le_sup_right) hu

include hf in
theorem entry_mem_conditioning (h : A ≤ N.commutant) (i j : I) (x : H →L[ℂ] H)
    (hx : x ∈ A ⊔ N) : siteEntry f i j x ∈ N := by
  let B := (A ⊔ N).commutant
  have he : N = (A ⊔ B).commutant := by
    rw [show A ⊔ B = N.commutant from (relative_commutant_join f hf h).symm,commutant_commutant]
  have hb : siteEntry f i j x ∈ B.commutant := by
    unfold B
    rw [commutant_commutant]
    exact entry_inside f (fun a b => (show A ≤ A ⊔ N from le_sup_left)
      (unit_mem_factor f hf a b)) _ _ _ hx
  rw [he]
  have ha := entry_mem_commutant f hf i j x
  apply mem_commutant_iff.mpr
  intro y hy
  have hh : A ⊔ B ≤ (A.commutant ⊓ B.commutant).commutant :=
    sup_le (vn_commute_flip inf_le_left) (vn_commute_flip inf_le_right)
  exact (mem_commutant_iff.mp (hh hy) _ (vn_inf_mem ha hb)).symm

end
end Entropy
