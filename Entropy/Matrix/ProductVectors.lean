import Entropy.Matrix.RelativeJoin

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


def vecForm (v : H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun x := ⟪v,x v⟫_ℂ
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def productVector (v : H) (z : Matrix I I ℂ) (r k : I) :=
  ∑ i, z r i • siteUnit f i k v

def productForm (v : H) (z : Matrix I I ℂ) :=
  ∑ r, ∑ k, vecForm (productVector f v z r k)

theorem entry_form (v : H) (i j : I) (x : H →L[ℂ] H) :
    vecForm v (siteEntry f i j x) =
      ∑ k, ⟪siteUnit f i k v,x (siteUnit f j k v)⟫_ℂ := by
  rw [siteEntry,map_sum]
  apply sum_congr rfl
  intro k _
  change ⟪v,siteUnit f k i (x (siteUnit f j k v))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    site_unit_star]

theorem product_expansion (v : H) (z : Matrix I I ℂ) (x : H →L[ℂ] H) :
    productForm f v z x =
      ∑ i, ∑ j, (star z * z) i j * vecForm v (siteEntry f i j x) := by
  simp only [productForm,LinearMap.sum_apply,entry_form,Matrix.mul_apply,star_eq_conjTranspose,
    conjTranspose_apply,Finset.sum_mul,Finset.mul_sum]
  simp only [vecForm,LinearMap.coe_mk,AddHom.coe_mk,productVector,map_sum,map_smul,
    sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,← mul_assoc]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext k
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext k
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro r _
  rw [mul_comm (z r j)]
  rfl

theorem product_on_unit (v : H) (z : Matrix I I ℂ) (a b : I) (x : H →L[ℂ] H)
    (hx : ∀ s t, Commute x (siteUnit f s t)) :
    productForm f v z (siteUnit f a b * x) = (star z * z) a b * vecForm v x := by
  rw [product_expansion]
  simp [entry_of_product f a b _ _ x hx,ite_and,apply_ite (vecForm v),mul_ite]

include hf in
theorem product_unique (h : A ≤ N.commutant) (φ ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
    (he : ∀ i j, ∀ y ∈ N, φ (siteUnit f i j * y) = ψ (siteUnit f i j * y))
    (x : H →L[ℂ] H) (hx : x ∈ A ⊔ N) : φ x = ψ x := by
  rw [← site_reconstruct f x,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_sum,map_sum]
    exact sum_congr rfl fun j _ => he i j _ (entry_mem_conditioning f hf h i j x hx)

end
end Entropy
