import Entropy.Matrix.StateMatrix
import Entropy.Matrix.FiniteAlgebra

namespace Entropy
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {A : AlgebraData} {I : Type} [Fintype I] [DecidableEq I]
  (φ : A →ₚ[ℂ] ℂ) (v : I → A)

def columnGram : Matrix I I ℂ := Matrix.of fun i j => φ (star (v i) * v j)

omit [DecidableEq I] in
theorem column_gram_pos (hf : ∀ a, 0 < a → 0 < φ a)
    (hv : ∀ x : I → ℂ, (∑ i, x i • v i) = 0 → x = 0) :
    (columnGram (A := A) φ v).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [columnGram,of_apply,conjTranspose_apply,← positive_functional_star (M := A),
      star_mul,star_star]
  · intro x hx
    let y := ∑ i, x i • v i
    have hy : 0 < star y * y :=
      lt_of_le_of_ne (star_mul_self_nonneg _) (fun he => hx (hv x (cstar_square_zero he.symm)))
    have h := hf _ hy
    unfold y at h
    simp only [star_sum,star_smul,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,
      map_sum,map_smul,smul_eq_mul] at h
    rw [Finset.sum_comm] at h
    simpa only [dotProduct,mulVec,columnGram,of_apply,Pi.star_apply,mul_sum,mul_assoc,
      mul_comm,mul_left_comm] using h

theorem column_gram_adjoint (f : A →ₐ[ℂ] Matrix I I ℂ)
    (hv : ∀ a i, a * v i = ∑ j, f a j i • v j) (a : A) :
    columnGram (A := A) φ v * f (star a) = star (f a) * columnGram (A := A) φ v := by
  ext i k
  have h : φ (star (v i) * (star a * v k)) = φ (star (a * v i) * v k) := by
    rw [star_mul,mul_assoc]
  rw [hv,hv a] at h
  simp only [star_sum,star_smul,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,
    map_sum,map_smul,smul_eq_mul] at h
  simpa only [Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,columnGram,
    of_apply,mul_comm] using h

def changeMatrixBasis (u : (Matrix I I ℂ)ˣ) :
    Matrix I I ℂ ≃ₐ[ℂ] Matrix I I ℂ where
  toFun X := u.val * X * (u⁻¹).val
  invFun X := (u⁻¹).val * X * u.val
  left_inv X := by simp [mul_assoc]
  right_inv X := by simp [mul_assoc]
  map_mul' X Y := by simp [mul_assoc]
  map_add' X Y := by simp [mul_add,add_mul]
  commutes' c := by rw [← Algebra.commutes]; simp [mul_assoc]

theorem gram_change_basis (f : A →ₐ[ℂ] Matrix I I ℂ)
    (M : Matrix I I ℂ) (hm : M.PosDef)
    (h : ∀ a, M * f (star a) = star (f a) * M) :
    ∃ e : Matrix I I ℂ ≃ₐ[ℂ] Matrix I I ℂ, ∀ a, e (f (star a)) = star (e (f a)) := by
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.posSemidef.nonneg
  have hu : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro he
    have hn := hm.det_pos.ne'
    rw [hS,Matrix.det_mul,he,mul_zero] at hn
    exact hn rfl
  obtain ⟨u,rfl⟩ := hu
  refine ⟨changeMatrixBasis u,fun a => ?_⟩
  have he := congrArg (fun X : Matrix I I ℂ => star ((u⁻¹).val : Matrix I I ℂ) * X * (u⁻¹).val) (h a)
  have hs : star ((u⁻¹).val : Matrix I I ℂ) * star u.val = 1 := by rw [← star_mul]; simp
  change u.val * f (star a) * (u⁻¹).val = star (u.val * f a * (u⁻¹).val)
  rw [star_mul,star_mul]
  simp only [hS,← mul_assoc,hs,one_mul] at he
  simpa [mul_assoc] using he

end
end Entropy
