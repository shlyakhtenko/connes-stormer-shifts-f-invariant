import Entropy.Matrix.SiteEntries
import Entropy.Matrix.ConjugationLimit

namespace Entropy
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f g : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hc : ∀ i j k l, Commute (siteUnit f i j) (siteUnit g k l))

def blockFlip := ∑ i, ∑ j, siteUnit f i j * siteUnit g j i

include hc

theorem blockFlip_star : star (blockFlip f g) = blockFlip f g := by
  simp only [blockFlip,star_sum,star_mul,site_unit_star]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (hc i j j i).eq.symm

theorem blockFlip_left (a b : I) :
    blockFlip f g * siteUnit f a b = ∑ i, siteUnit f i b * siteUnit g a i := by
  rw [blockFlip,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_mul,sum_eq_single a]
  · rw [mul_assoc,← (hc _ _ _ _).eq,← mul_assoc,site_unit_mul,if_pos rfl]
  · intro j _ hj
    rw [mul_assoc,← (hc _ _ _ _).eq,← mul_assoc,site_unit_mul,if_neg hj,zero_mul]
  simp

theorem blockFlip_intertwine (a b : I) :
    blockFlip f g * siteUnit f a b = siteUnit g a b * blockFlip f g := by
  rw [blockFlip_left f g hc,blockFlip,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum,sum_eq_single b]
  · rw [← mul_assoc,← (hc _ _ _ _).eq,mul_assoc,site_unit_mul,if_pos rfl]
  · intro j _ hj
    rw [← mul_assoc,← (hc _ _ _ _).eq,mul_assoc,site_unit_mul,if_neg hj.symm,mul_zero]
  simp

theorem blockFlip_square : blockFlip f g * blockFlip f g = 1 := by
  conv_lhs => rhs; unfold blockFlip
  rw [Finset.mul_sum,← site_unit_sum g]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  calc
    _ = ∑ b, siteUnit f b b * siteUnit g a a := by
      apply sum_congr rfl
      intro b _
      rw [← mul_assoc,blockFlip_left f g hc,sum_mul,sum_eq_single b]
      · rw [mul_assoc,site_unit_mul,if_pos rfl]
      · intro i _ hi
        rw [mul_assoc,site_unit_mul,if_neg hi,mul_zero]
      simp
    _ = _ := by rw [← sum_mul,site_unit_sum,one_mul]

theorem blockFlip_unitary : blockFlip f g ∈ unitary (H →L[ℂ] H) :=
  ⟨by rw [blockFlip_star f g hc,blockFlip_square f g hc],
    by rw [blockFlip_star f g hc,blockFlip_square f g hc]⟩

omit hc in
theorem blockFlip_central (M : VonNeumannAlgebra H) (ξ : H) (t : I → I → ℝ)
    (hf : ∀ i j, stateEigen M ξ (t i j) (siteUnit f i j))
    (hg : ∀ i j, stateEigen M ξ (t i j) (siteUnit g i j)) :
    blockFlip f g ∈ stateCentralizer M ξ := by
  apply (stateCentralizer M ξ).toStarSubalgebra.sum_mem
  intro i _
  apply (stateCentralizer M ξ).toStarSubalgebra.sum_mem
  intro j _
  rw [← site_unit_star g i j]
  apply (stateCentralizer_iff _ _ _).mpr
  have h := M.toStarSubalgebra.star_mem' (hg i j).1
  refine ⟨M.mul_mem (hf i j).1 h,fun y hy => ?_⟩
  change vecForm ξ (siteUnit f i j * star (siteUnit g i j) * y) =
    vecForm ξ (y * (siteUnit f i j * star (siteUnit g i j)))
  rw [mul_assoc,(hf i j).2 _ (M.mul_mem h hy),← mul_assoc y,
    eigen_adjoint M ξ (hg i j) _ (M.mul_mem hy (hf i j).1),mul_assoc]

end
end Entropy
