import Entropy.Matrix.KernelOperator

namespace Entropy
open scoped InnerProductSpace ComplexOrder
noncomputable section
variable {M A B : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (u : Channel A M) (v : Channel B M)

theorem square_complement (a : A) :
    ∃ b : A, star a * a + star b * b = ((‖a‖ : ℂ)^2) • (1 : A) := by
  have h : star a * a ≤ ‖a‖^2 • (1 : A) := by
    simpa only [star_one,one_mul,mul_one,CStarRing.norm_star_mul_self,sq] using
      (CStarAlgebra.star_left_conjugate_le_norm_smul (a := (1 : A)) (b := star a * a))
  obtain ⟨b,hb⟩ := star_factor (sub_nonneg.mpr h)
  refine ⟨b,?_⟩
  rw [← hb,add_sub_cancel,← Complex.ofReal_pow,Complex.coe_smul]

abbrev couplingSpace := kernelHilbert (couplingKernel p u v)
def couple (x : A) (y : B) := kernelPoint (couplingKernel p u v) (x,y)

theorem couple_inner (x r : A) (y s : B) :
    ⟪couple p u v x y,couple p u v r s⟫_ℂ = p.form (u (star x * r)) (v (s * star y)) :=
  kernel_inner _ _ _

theorem left_coupling_operator (a : A) :
    ∃ T : couplingSpace p u v →L[ℂ] couplingSpace p u v,
      ∀ x y, T (couple p u v x y) = couple p u v (a*x) y := by
  obtain ⟨b,hb⟩ := square_complement (A := A) a
  let g := fun (c : A) (z : A × B) => (c*z.1,z.2)
  let K := couplingKernel p u v
  have he (x y : A × B) : K.coeff (g a x) (g a y) + K.coeff (g b x) (g b y) =
      (‖a‖ : ℂ)^2 * K.coeff x y := by
    have hs : star (a*x.1) * (a*y.1) + star (b*x.1) * (b*y.1) =
        (‖a‖ : ℂ)^2 • (star x.1 * y.1) := by
      rw [star_mul,star_mul,← mul_assoc,← mul_assoc,
        ← add_mul,mul_assoc (star x.1),mul_assoc (star x.1),← mul_add,hb,mul_smul_comm,
        mul_one,smul_mul_assoc]
    simp only [K,g,couplingKernel,← LinearMap.add_apply,← map_add,hs,map_smul,
      LinearMap.smul_apply,smul_eq_mul]
  exact ⟨kernelOperator K (g a) (g b) _ (norm_nonneg a) he,
    fun x y => kernel_operator_point K (g a) (g b) _ (norm_nonneg a) he (x,y)⟩

theorem right_coupling_operator (a : B) :
    ∃ T : couplingSpace p u v →L[ℂ] couplingSpace p u v,
      ∀ x y, T (couple p u v x y) = couple p u v x (y*a) := by
  obtain ⟨b,hb⟩ := square_complement (A := B) (star a)
  rw [star_star,norm_star] at hb
  let g := fun (c : B) (z : A × B) => (z.1,z.2*c)
  let K := couplingKernel p u v
  have he (x y : A × B) : K.coeff (g a x) (g a y) + K.coeff (g (star b) x) (g (star b) y) =
      (‖a‖ : ℂ)^2 * K.coeff x y := by
    have hs : y.2*a * star (x.2*a) + y.2*star b * star (x.2*star b) =
        (‖a‖ : ℂ)^2 • (y.2 * star x.2) := by
      rw [star_mul,star_mul,star_star,← mul_assoc,← mul_assoc,
        ← add_mul,mul_assoc y.2,mul_assoc y.2,← mul_add,hb,mul_smul_comm,mul_one,smul_mul_assoc]
    simp only [K,g,couplingKernel,← map_add,hs,map_smul,smul_eq_mul]
  exact ⟨kernelOperator K (g a) (g (star b)) _ (norm_nonneg a) he,
    fun x y => kernel_operator_point K (g a) (g (star b)) _ (norm_nonneg a) he (x,y)⟩

end
end Entropy
