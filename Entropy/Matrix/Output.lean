import Entropy.Matrix.Processing
namespace Entropy
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def outputMatrix (φ : MatrixChannel κ ι) (ρ : Density ι) : Matrix κ κ ℂ :=
  Matrix.of fun i j => (ρ.matrix * φ (Matrix.single j i 1)).trace

theorem output_trace (φ : MatrixChannel κ ι) (ρ : Density ι) (X : Matrix κ κ ℂ) :
    (ρ.matrix * φ X).trace = (outputMatrix φ ρ * X).trace := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    have he : φ 0 = 0 := map_zero φ.cp
    rw [he,mul_zero,mul_zero,trace_zero,trace_zero]
  | h_add A B h k =>
    have he : φ (A+B) = φ A + φ B := map_add φ.cp _ _
    rw [he,mul_add,mul_add,trace_add,trace_add,h,k]
  | h_std_basis i j z =>
    have he : φ (single i j z) = z • φ (single i j 1) := by
      simpa [Matrix.smul_single] using (map_smul φ.cp z (single i j 1))
    rw [he,Matrix.mul_smul,trace_smul,trace_mul_single]
    change z * _ = _ * z
    rw [mul_comm]
    rfl

theorem output_positive (φ : MatrixChannel κ ι) (ρ : Density ι) :
    (outputMatrix φ ρ).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [conjTranspose_apply,outputMatrix,of_apply,← trace_conjTranspose,
      conjTranspose_mul,ρ.positive.isHermitian.eq]
    rw [trace_mul_comm]
    have he : (φ (single i j 1) : Matrix ι ι ℂ)ᴴ = φ (single j i 1) := by
      have h := channel_star φ (single i j 1)
      simpa [star_eq_conjTranspose] using h.symm
    rw [he]
  · intro x
    have ht := output_trace φ ρ (vecMulVec x (star x))
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at ht
    rw [← ht]
    have hp : (0 : Matrix ι ι ℂ) ≤ φ (vecMulVec x (star x)) := by
      obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
        (posSemidef_vecMulVec_self_star x).nonneg
      rw [hW]
      exact (star_mul_self_nonneg (φ W)).trans (channel_schwarz φ W)
    obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ρ.positive.nonneg
    rw [hZ,← trace_mul_cycle]
    exact (hp.posSemidef.mul_mul_conjTranspose_same Z).trace_nonneg

def pullDensity (φ : MatrixChannel κ ι) (ρ : Density ι) : Density κ where
  matrix := outputMatrix φ ρ
  positive := output_positive φ ρ
  normalized := by
    have h := output_trace φ ρ 1
    have he : φ 1 = 1 := φ.unital
    rw [he, Matrix.mul_one,Matrix.mul_one,ρ.normalized] at h
    exact h.symm

theorem pulls_output (φ : MatrixChannel κ ι) (ρ : Density ι) :
    Pulls φ ρ (pullDensity φ ρ) := output_trace φ ρ

theorem pulls_unique {φ : MatrixChannel κ ι} {ρ : Density ι} {η : Density κ}
    (h : Pulls φ ρ η) : pullDensity φ ρ = η := by
  apply density_ext
  ext i j
  have he := h (single j i 1)
  rw [trace_mul_single] at he
  change _ = η.matrix i j * 1 at he
  rw [mul_one] at he
  exact he

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
theorem output_information {Φ : MatrixChannel (α × β) (ι × κ)}
    {u : MatrixChannel α ι} {v : MatrixChannel β κ} (hl : ActsLocally Φ u v)
    (μ : Density (ι × κ)) : mutualInfo (pullDensity Φ μ) ≤ mutualInfo μ :=
  data_processing (pulls_output Φ μ) hl

end
end Entropy
