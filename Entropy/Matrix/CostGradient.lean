import Entropy.Matrix.TraceDuality

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

variable (v : H)

variable (z : Matrix I I ℂ) (hz : ∀ i j, (star z * z) i j = siteTrace I (single i j 1))
  (t : ℝ)

theorem vec_star_form (x : H →L[ℂ] H) : vecForm v (star x) = star (vecForm v x) := by
  change ⟪v,star x v⟫_ℂ = star ⟪v,x v⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    Complex.star_def,inner_conj_symm]

theorem product_star_form (x : H →L[ℂ] H) :
    productForm f v z (star x) = star (productForm f v z x) := by
  simp only [productForm,LinearMap.sum_apply,star_sum,vec_star_form]

include hz in
theorem cost_as_form (x : H →L[ℂ] H) :
    (siteCost f v t x : ℂ) = vecForm v (star (1-x) * (1-x)) +
      (t:ℂ) * productForm f v z (x * star x) := by
  have he := trace_energy_form f v z hz (star x)
  rw [star_star] at he
  have hn (y : H →L[ℂ] H) : vecForm v (star y * y) = (↑‖y v‖ : ℂ)^2 := by
    simp [vecForm,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  rw [he,hn]
  simp [siteCost]

def costGradient (b : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun x := vecForm v (star (1-b) * x) - (t:ℂ) * productForm f v z (x * star b)
  map_add' x y := by rw [mul_add,add_mul,map_add,map_add,mul_add]; ring
  map_smul' r x := by
    rw [mul_smul_comm,smul_mul_assoc,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    simp only [RingHom.id_apply,smul_eq_mul]
    ring

def costQuadratic (x : H →L[ℂ] H) := ‖x v‖ ^ 2 + t * traceEnergy f v (star x)

include hz in
theorem cost_variation (b x : H →L[ℂ] H) :
    siteCost f v t (b+x) = siteCost f v t b + costQuadratic f v t x -
      2 * (costGradient f v z t b x).re := by
  have he := trace_energy_form f v z hz (star x)
  rw [star_star] at he
  have hh : vecForm v (star x * x) = (↑‖x v‖ : ℂ)^2 := by
    simp [vecForm,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  have hc (w : ℂ) : (↑(2*w.re) : ℂ) = w + star w := by
    apply Complex.ext <;> simp
    ring
  apply Complex.ofReal_injective
  rw [cost_as_form f v z hz,costQuadratic,Complex.ofReal_sub,
    hc,Complex.ofReal_add,cost_as_form f v z hz,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,← hh,← he]
  simp only [costGradient,LinearMap.coe_mk,AddHom.coe_mk,← sub_sub,star_sub,star_add,
    star_mul,← vec_star_form,← product_star_form,star_star,star_one]
  simp only [sub_mul,mul_sub,add_mul,mul_add,map_add,map_sub,Complex.star_def,Complex.conj_ofReal]
  ring

end
end Entropy
