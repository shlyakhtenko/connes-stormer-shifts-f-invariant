import Entropy.Matrix.RowCost

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

variable (v : H)

open MeasureTheory
variable (B : VonNeumannAlgebra H) (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)

def relativeCost (t : ℝ) (x : H →L[ℂ] H) :=
  ‖v-x v‖^2 + t * (ψ (x * star x)).re

def relativeInf (t : ℝ) := sInf (relativeCost v ψ t '' (B : Set (H →L[ℂ] H)))

def relativeKernel (s : ℝ) :=
  (1-s-relativeInf v B ψ ((1-s)/s)) / (s*(1-s))

/-- The variational integral with the parameter t = (1-s)/s.
Finiteness is proved separately for the reference states used below. -/
def relativeIntegral := ∫ s in Set.Ioo (0:ℝ) 1, relativeKernel v B ψ s

def diagonalReference : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
  ∑ i, ∑ k, (siteMass f v i : ℂ) • vecForm (siteUnit f i k v)

theorem diagonal_cost (t : ℝ) (x : H →L[ℂ] H) :
    relativeCost v (diagonalReference f v) t x =
      ∑ i, rowCost f v i (siteMass f v i * t) x := by
  have he (w : H) : (vecForm w (x * star x)).re = ‖star x w‖^2 := by
    change (⟪w,x (star x w)⟫_ℂ).re = _
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  simp only [relativeCost,diagonalReference,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,he,rowCost,Finset.sum_add_distrib,row_decomposition,rowEnergy,← Finset.mul_sum]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [Nonempty I] (hu : ∀ i, siteUnit f i i ∈ B)

include hu in
theorem diagonal_inf {t : ℝ} (ht : 0 ≤ t) :
    relativeInf v B (diagonalReference f v) t =
      ∑ i, rowInf f v B i (siteMass f v i * t) := by
  have hb (x : H →L[ℂ] H) : 0 ≤ relativeCost v (diagonalReference f v) t x := by
    rw [diagonal_cost]
    unfold rowCost rowEnergy siteMass
    positivity
  unfold relativeInf
  apply le_antisymm
  · apply row_sum_inf f v B hu
    intro x hx
    rw [← diagonal_cost]
    exact csInf_le ⟨0,by rintro _ ⟨y,_,rfl⟩; exact hb y⟩ ⟨x,hx,rfl⟩
  · refine le_csInf ⟨_,0,B.zero_mem,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [diagonal_cost]
    exact sum_le_sum fun i _ => row_inf_le f v B i (mul_nonneg (sq_nonneg _) ht) x hx

end
end Entropy
