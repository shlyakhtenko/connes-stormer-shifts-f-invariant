import Entropy.Matrix.ReferenceIntegral

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


variable (v : H) (hv : ‖v‖ = 1)

theorem represented_entry (X : Matrix I I ℂ) (i j : I) :
    siteEntry f i j (f X) = X i j • (1 : H →L[ℂ] H) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp [siteEntry]
  | h_add x y hx hy =>
    simp only [siteEntry,map_add,mul_add,add_mul,Finset.sum_add_distrib,
      Matrix.add_apply,add_smul] at *
    rw [hx,hy]
  | h_std_basis a b t =>
    have he : single a b t = t • single a b (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    have hu := entry_of_product f a b i j 1 (fun _ _ => Commute.one_left _)
    rw [mul_one] at hu
    have hm : siteEntry f i j (t • siteUnit f a b) = t • siteEntry f i j (siteUnit f a b) := by
      simp only [siteEntry,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]
    conv_lhs => rw [he,map_smul]
    change siteEntry f i j (t • siteUnit f a b) = _
    rw [hm,hu,single_apply]
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha,hb,eq_comm]

include hv in
theorem matrix_row_energy (X : Matrix I I ℂ) (i : I) :
    rowEnergy f v i (f X) = ((X * star X) i i).re := by
  have he := entry_form f v i i (f (X * star X))
  rw [represented_entry,map_smul,vecForm_one v hv,smul_eq_mul,mul_one,map_mul,map_star] at he
  rw [he,Complex.re_sum]
  apply sum_congr rfl
  intro k _
  rw [ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) (star (f X) (siteUnit f i k v))

end
end Entropy
