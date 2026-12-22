import Entropy.Matrix.FullCoordinates
import Mathlib.Analysis.InnerProductSpace.StarOrder

namespace Entropy
open Matrix Finset
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {T : AlgebraData} (f : Matrix I I ℂ →⋆ₐ[ℂ] T) (g : Matrix K K ℂ →⋆ₐ[ℂ] T)
  (hc : ∀ x y, Commute (f x) (g y))

def pairUnit (i j : I × K) :=
  f (single i.1 j.1 1) * g (single i.2 j.2 1)

include hc in
theorem pair_unit_mul (i j k l : I × K) :
    pairUnit f g i j * pairUnit f g k l =
      if j = k then pairUnit f g i l else 0 := by
  unfold pairUnit
  rw [← mul_assoc,mul_assoc (f _),← (hc _ _).eq,← mul_assoc, mul_assoc (f _ * f _),
    ← map_mul,← map_mul]
  by_cases h : j.1 = k.1
  · by_cases e : j.2 = k.2
    · have he := Prod.ext h e
      subst k
      rw [single_mul_single_same,single_mul_single_same,one_mul,if_pos rfl]
    · rw [single_mul_single_of_ne (1 : ℂ) _ _ _ e,map_zero,mul_zero,if_neg (fun t => e (congrArg Prod.snd t))]
  · rw [single_mul_single_of_ne (1 : ℂ) _ _ _ h,map_zero,zero_mul,if_neg (fun t => h (congrArg Prod.fst t))]

include hc in
theorem commuting_matrix_product [Nonempty I] [Nonempty K] :
    ∃ j : Matrix (I × K) (I × K) ℂ →⋆ₐ[ℂ] T, ∀ i k, j (single i k 1) = pairUnit f g i k := by
  let o := Classical.arbitrary (I × K)
  have hstar (i : I × K) : star (pairUnit f g o i) = pairUnit f g i o := by
    simp only [pairUnit,star_mul,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one]
    exact (hc _ _).symm.eq
  have he (i j : I × K) : pairUnit f g i j =
      ∑ _ : Unit, star (pairUnit f g o i) * pairUnit f g o j := by
    simp [hstar,pair_unit_mul f g hc]
  have hu : ∑ i, pairUnit f g i i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [pairUnit,← mul_sum,← map_sum,Matrix.sum_single_one,map_one,mul_one]
  let u := gramChannel (pairUnit f g) (fun _ : Unit => pairUnit f g o) he hu
  have h (i j : I × K) : u (single i j 1) = pairUnit f g i j := fromUnits_single _ _ _
  have hm (i j k l : I × K) : u (single i j 1) * u (single k l 1) =
      if j = k then u (single i l 1) else 0 := by
    rw [h,h,h,pair_unit_mul f g hc]
  exact ⟨homOfUnits u hm,h⟩

end
end Entropy
