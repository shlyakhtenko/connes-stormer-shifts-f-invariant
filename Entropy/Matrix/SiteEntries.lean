import Entropy.Matrix.FiniteSiteFactors

namespace Entropy
open Matrix Finset VonNeumannAlgebra
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

def siteUnit (i j : I) := f (single i j 1)
def siteEntry (i j : I) (x : H →L[ℂ] H) := ∑ k, siteUnit f k i * x * siteUnit f j k

theorem site_unit_mul (i j k l : I) :
    siteUnit f i j * siteUnit f k l = if j = k then siteUnit f i l else 0 := by
  unfold siteUnit
  rw [← map_mul]
  split
  · next h => subst k; rw [single_mul_single_same,one_mul]
  · next h => rw [single_mul_single_of_ne (1 : ℂ) _ _ _ h,map_zero]

theorem site_unit_star (i j : I) : star (siteUnit f i j) = siteUnit f j i := by
  unfold siteUnit
  rw [← map_star,star_eq_conjTranspose,conjTranspose_single,star_one]

theorem site_unit_sum : ∑ i, siteUnit f i i = 1 := by
  unfold siteUnit
  rw [← map_sum,Matrix.sum_single_one,map_one]

theorem site_entry_left (a b i j : I) (x : H →L[ℂ] H) :
    siteUnit f a b * siteEntry f i j x = siteUnit f a i * x * siteUnit f j b := by
  rw [siteEntry,Finset.mul_sum,sum_eq_single b]
  · rw [← mul_assoc,← mul_assoc,site_unit_mul,if_pos rfl]
  · intro k _ h
    rw [← mul_assoc,← mul_assoc,site_unit_mul,if_neg (Ne.symm h),zero_mul,zero_mul]
  · simp

theorem site_entry_commutes (a b i j : I) (x : H →L[ℂ] H) :
    Commute (siteUnit f a b) (siteEntry f i j x) := by
  change siteUnit f a b * siteEntry f i j x = siteEntry f i j x * siteUnit f a b
  rw [site_entry_left,siteEntry,Finset.sum_mul,sum_eq_single a]
  · rw [mul_assoc (siteUnit f a i * x),site_unit_mul,if_pos rfl]
  · intro k _ h
    rw [mul_assoc (siteUnit f k i * x),site_unit_mul,if_neg h,mul_zero]
  · simp

theorem site_reconstruct (x : H →L[ℂ] H) :
    ∑ i, ∑ j, siteUnit f i j * siteEntry f i j x = x := by
  simp only [site_entry_left,← Finset.mul_sum,site_unit_sum,mul_one,← Finset.sum_mul,one_mul]

theorem entry_of_product (a b i j : I) (x : H →L[ℂ] H) (hx : ∀ s t, Commute x (siteUnit f s t)) :
    siteEntry f i j (siteUnit f a b * x) = if i = a ∧ j = b then x else 0 := by
  unfold siteEntry
  simp_rw [← mul_assoc (siteUnit f _ i),site_unit_mul]
  by_cases hi : i = a
  · by_cases hj : j = b
    · simp only [hi,hj,if_true,true_and]
      simp_rw [mul_assoc,(hx _ _).eq,← mul_assoc,site_unit_mul,if_true]
      rw [← Finset.sum_mul,site_unit_sum,one_mul]
    · simp only [hi,if_true,true_and,if_neg hj]
      apply sum_eq_zero
      intro k _
      rw [mul_assoc,(hx _ _).eq,← mul_assoc,site_unit_mul,if_neg (Ne.symm hj),zero_mul]
  · simp [hi]

end
end Entropy
