import Entropy.Matrix.SiteOptimizer
import Entropy.Matrix.CostStationary

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


variable (v : H) (z : Matrix I I ℂ) (hz : ∀ i j, (star z * z) i j = siteTrace I (single i j 1))
  (h : A ≤ N.commutant) {t : ℝ}

def diagonalProduct (N : VonNeumannAlgebra H) : Prop :=
  ∀ i j, ∀ y ∈ N, vecForm v (siteUnit f i j * y) =
    if i = j then (siteMass f v i : ℂ) * vecForm v y else 0

include hf hz h in
theorem gradient_entry (r : I → ℝ) (i j : I) (y : H →L[ℂ] H) (hy : y ∈ N) :
    costGradient f v z t (diagonalTrial f r) (siteUnit f i j * y) =
      (↑(1-r i) : ℂ) * vecForm v (siteUnit f i j * y) -
      (t:ℂ) * ((r j : ℂ) * (siteTrace I (single i j 1) * vecForm v y)) := by
  have hm : diagonalTrial f r ∈ A := A.toStarSubalgebra.sum_mem fun k _ =>
    A.toStarSubalgebra.smul_mem (unit_mem_factor f hf k k) _
  have hc := mem_commutant_iff.mp (h hm) y hy
  have he := product_factorizes f hf h v z (siteTrace I) hz (single i j 1) y hy
  change productForm f v z (siteUnit f i j * y) = _ at he
  change vecForm v (star (1-diagonalTrial f r) * (siteUnit f i j * y)) -
    (t:ℂ)*productForm f v z (siteUnit f i j * y * star (diagonalTrial f r)) = _
  rw [trial_complement,trial_adjoint,trial_adjoint,← mul_assoc,trial_left,
    smul_mul_assoc,map_smul,smul_eq_mul,mul_assoc (siteUnit f i j),hc,← mul_assoc,
    trial_right,smul_mul_assoc,map_smul,smul_eq_mul,he]

variable [Nonempty I]

include hf hz h in
theorem gradient_entry_zero (ht : 0 < t) (i j : I) (y : H →L[ℂ] H) (hy : y ∈ N) :
    costGradient f v z t (siteOptimizer f v t) (siteUnit f i j * y) = 0 ↔
      vecForm v (siteUnit f i j * y) =
        if i = j then (siteMass f v i : ℂ) * vecForm v y else 0 := by
  let d := (Fintype.card I : ℝ)
  let p := siteMass f v i
  let r := optimalWeight d p t
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 ≤ p := sq_nonneg _
  have hr : (↑(1-r) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr (weight_lt_one hd hp ht)).ne'
  rw [siteOptimizer,gradient_entry f hf v z hz h _ i j y hy,sub_eq_zero]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have he : (↑(1-r) : ℂ) * p = (t:ℂ) * (r * (d:ℂ)⁻¹) := by
      exact_mod_cast weight_eq hd hp ht
    have hs : siteTrace I (single i i 1) = (d:ℂ)⁻¹ := by simp [siteTrace,d]
    rw [hs]
    change (↑(1-r) : ℂ) * _ = (t:ℂ) * (r * ((d:ℂ)⁻¹ * _)) ↔ _
    rw [← mul_assoc (r:ℂ),← mul_assoc (t:ℂ),← he,mul_assoc,mul_right_inj' hr]
  · have hs : siteTrace I (single i j 1) = 0 := by
      simp [siteTrace,trace_single_eq_of_ne i j _ hij]
    rw [hs,if_neg hij,zero_mul,mul_zero,mul_zero,mul_eq_zero,or_iff_right hr]

include hf h in
theorem optimizer_iff (ht : 0 < t) :
    siteInf f v (A ⊔ N) t = siteCost f v t (siteOptimizer f v t) ↔ diagonalProduct f v N := by
  obtain ⟨b,hb⟩ := trace_root I
  have hm : siteOptimizer f v t ∈ A ⊔ N :=
    (show A ≤ A ⊔ N from le_sup_left) (optimizer_mem f v hf t)
  rw [cost_stationary f v b hb t ht.le _ _ hm]
  constructor
  · intro he i j y hy
    exact (gradient_entry_zero f hf v b hb h ht i j y hy).mp
      (he _ ((A ⊔ N).mul_mem ((show A ≤ A ⊔ N from le_sup_left) (unit_mem_factor f hf i j))
        ((show N ≤ A ⊔ N from le_sup_right) hy)))
  · intro he x hx
    rw [← site_reconstruct f x,map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_sum]
    apply sum_eq_zero
    intro j _
    have hy := entry_mem_conditioning f hf h i j x hx
    exact (gradient_entry_zero f hf v b hb h ht i j _ hy).mpr (he i j _ hy)

end
end Entropy
