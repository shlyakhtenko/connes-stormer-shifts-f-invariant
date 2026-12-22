import Entropy.Matrix.ProductVectors
import Entropy.Matrix.Compression
import Entropy.Matrix.NormalAction

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
attribute [local instance] matrixCStar

theorem marginal_root [Nonempty I] (v : H) :
    ∃ z : Matrix I I ℂ, ∀ i j, (star z * z) i j = vecForm v (siteUnit f i j) := by
  let o := Classical.arbitrary I
  let w := fun i => siteUnit f o i v
  obtain ⟨z,hz⟩ := star_factor (posSemidef_gram ℂ w).nonneg
  refine ⟨z,fun i j => ?_⟩
  rw [← hz,gram_apply]
  change ⟪siteUnit f o i v,siteUnit f o j v⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    site_unit_star,← ContinuousLinearMap.mul_apply,site_unit_mul,if_pos rfl]
  rfl

def siteTrace (I : Type) [Fintype I] : Matrix I I ℂ →ₗ[ℂ] ℂ where
  toFun x := (Fintype.card I : ℂ)⁻¹ * x.trace
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp [mul_left_comm]

theorem trace_root (I : Type) [Fintype I] [DecidableEq I] :
    ∃ z : Matrix I I ℂ, ∀ i j, (star z * z) i j = siteTrace I (single i j 1) := by
  have h : 0 ≤ (Fintype.card I : ℂ)⁻¹ • (1 : Matrix I I ℂ) :=
    smul_nonneg (by positivity) zero_le_one
  obtain ⟨z,hz⟩ := star_factor h
  refine ⟨z,fun i j => ?_⟩
  rw [← hz,Matrix.smul_apply]
  by_cases hij : i = j
  · subst j
    simp [siteTrace,trace_single_eq_same]
  · simp [siteTrace,trace_single_eq_of_ne i j _ hij,hij]

include hf in
theorem product_factorizes (h : A ≤ N.commutant) (v : H) (z : Matrix I I ℂ)
    (φ : Matrix I I ℂ →ₗ[ℂ] ℂ) (hz : ∀ i j, (star z * z) i j = φ (single i j 1))
    (X : Matrix I I ℂ) (y : H →L[ℂ] H) (hy : y ∈ N) :
    productForm f v z (f X * y) = φ X * vecForm v y := by
  have hc : ∀ i j, Commute y (siteUnit f i j) :=
    fun i j => mem_commutant_iff.mp (h (unit_mem_factor f hf i j)) _ hy
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add a b ha hb => rw [map_add,add_mul,map_add,ha,hb,map_add,add_mul]
  | h_std_basis i j t =>
    have he : single i j t = t • single i j (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,smul_mul_assoc,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      ← show siteUnit f i j = f (single i j 1) from rfl,product_on_unit f v z i j y hc,hz,mul_assoc]

attribute [local instance] vpGroup vpSpace

theorem product_normal (v : H) (z : Matrix I I ℂ) (B : VonNeumannAlgebra H) :
    ∃ w : vectorSpacePredual B, ∀ a : vnData B,
      productForm f v z (B.toStarSubalgebra.subtype a) = (concretePredual B).symm a w := by
  choose w hw using fun r k =>
    vn_normal B (productVector f v z r k) (productVector f v z r k)
  refine ⟨∑ r, ∑ k, w r k,fun a => ?_⟩
  simp only [productForm,LinearMap.sum_apply,map_sum,← hw]
  rfl

omit [CompleteSpace H] in
theorem vecForm_one (v : H) (hv : ‖v‖ = 1) : vecForm v 1 = 1 := by
  change ⟪v,v⟫_ℂ = 1
  simp [inner_self_eq_norm_sq_to_K,hv]

theorem product_positive (v : H) (z : Matrix I I ℂ) (x : H →L[ℂ] H) :
    0 ≤ productForm f v z (star x * x) := by
  simp only [productForm,LinearMap.sum_apply]
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun k _ => ?_
  let w := productVector f v z r k
  change 0 ≤ ⟪w,star x (x w)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  rw [inner_self_eq_norm_sq_to_K]
  positivity

include hf in
theorem product_unital (h : A ≤ N.commutant) (v : H) (hv : ‖v‖ = 1) (z : Matrix I I ℂ)
    (φ : Matrix I I ℂ →ₗ[ℂ] ℂ) (hφ : φ 1 = 1)
    (hz : ∀ i j, (star z * z) i j = φ (single i j 1)) :
    productForm f v z 1 = 1 := by
  simpa only [map_one,mul_one,hφ,vecForm_one v hv] using
    product_factorizes f hf h v z φ hz 1 1 N.one_mem

theorem trace_one_site (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    siteTrace I 1 = 1 := by
  simp [siteTrace, Fintype.card_ne_zero]

include hf in
theorem marginal_product [Nonempty I] (h : A ≤ N.commutant) (v : H) (hv : ‖v‖ = 1) :
    ∃ z : Matrix I I ℂ, productForm f v z 1 = 1 ∧
      ∀ a ∈ A, ∀ y ∈ N, productForm f v z (a * y) = vecForm v a * vecForm v y := by
  obtain ⟨z,hz⟩ := marginal_root f v
  let φ := (vecForm v).comp f.toLinearMap
  have he : φ 1 = 1 := by
    change vecForm v (f 1) = 1
    rw [map_one,vecForm_one v hv]
  refine ⟨z,product_unital f hf h v hv z φ he hz,fun a ha y hy => ?_⟩
  obtain ⟨X,rfl⟩ := (hf _).mp ha
  exact product_factorizes f hf h v z φ hz X y hy

include hf in
theorem trace_product [Nonempty I] (h : A ≤ N.commutant) (v : H) (hv : ‖v‖ = 1) :
    ∃ z : Matrix I I ℂ, productForm f v z 1 = 1 ∧
      ∀ X, ∀ y ∈ N, productForm f v z (f X * y) = siteTrace I X * vecForm v y := by
  obtain ⟨z,hz⟩ := trace_root I
  exact ⟨z,product_unital f hf h v hv z _ (trace_one_site I) hz,
    product_factorizes f hf h v z (siteTrace I) hz⟩

end
end Entropy
