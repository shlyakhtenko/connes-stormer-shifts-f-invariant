import Entropy.Matrix.EventualPhase
import Entropy.Matrix.SiteEntries

namespace Entropy
open Matrix Filter
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (z : I → Circle)

def siteDiagonal := ∑ i, (z i : ℂ) • siteUnit f i i

theorem diagonal_left (i j : I) :
    siteDiagonal f z * siteUnit f i j = (z i : ℂ) • siteUnit f i j := by
  rw [siteDiagonal,Finset.sum_mul,Finset.sum_eq_single i]
  · rw [smul_mul_assoc,site_unit_mul,if_pos rfl]
  · intro k _ hk
    rw [smul_mul_assoc,site_unit_mul,if_neg hk,smul_zero]
  · simp

theorem diagonal_right (i j : I) :
    siteUnit f i j * siteDiagonal f z = (z j : ℂ) • siteUnit f i j := by
  rw [siteDiagonal,Finset.mul_sum,Finset.sum_eq_single j]
  · rw [mul_smul_comm,site_unit_mul,if_pos rfl]
  · intro k _ hk
    rw [mul_smul_comm,site_unit_mul,if_neg hk.symm,smul_zero]
  · simp

theorem diagonal_unitary : siteDiagonal f z ∈ unitary (H →L[ℂ] H) := by
  have e : star (siteDiagonal f z) = ∑ i, (↑((z i)⁻¹) : ℂ) • siteUnit f i i := by
    simp only [siteDiagonal,star_sum,star_smul,site_unit_star,Circle.coe_inv_eq_conj,Complex.star_def]
  constructor
  · rw [e,Finset.sum_mul,← site_unit_sum f]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc,diagonal_right,smul_smul,← Circle.coe_mul,inv_mul_cancel,
      Circle.coe_one,one_smul]
  · rw [e,Finset.mul_sum,← site_unit_sum f]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm,diagonal_left,smul_smul,← Circle.coe_mul,inv_mul_cancel,
      Circle.coe_one,one_smul]

theorem diagonal_central {M : VonNeumannAlgebra H} {ξ : H}
    (h : ∀ i, siteUnit f i i ∈ stateCentralizer M ξ) :
    siteDiagonal f z ∈ stateCentralizer M ξ :=
  (stateCentralizer M ξ).toStarSubalgebra.sum_mem (fun i _ =>
    (stateCentralizer M ξ).toStarSubalgebra.smul_mem (h i) _)

end
end Entropy
