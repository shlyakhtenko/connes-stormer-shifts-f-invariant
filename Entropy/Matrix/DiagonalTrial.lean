import Entropy.Matrix.TraceDuality

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

variable (v : H)

def siteMass (i : I) := ‖siteUnit f i i v‖ ^ 2

theorem mass_form (i : I) : vecForm v (siteUnit f i i) = (siteMass f v i : ℂ) := by
  have he : star (siteUnit f i i) * siteUnit f i i = siteUnit f i i := by
    rw [site_unit_star,site_unit_mul,if_pos rfl]
  rw [← he]
  simp [vecForm,siteMass,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]

theorem mass_sum (hv : ‖v‖ = 1) : ∑ i, siteMass f v i = 1 := by
  have he := congrArg (vecForm v) (site_unit_sum f)
  simp only [map_sum,mass_form,vecForm_one v hv] at he
  exact_mod_cast he

def diagonalTrial (r : I → ℝ) := ∑ i, (r i : ℂ) • siteUnit f i i

theorem trial_adjoint (r : I → ℝ) : star (diagonalTrial f r) = diagonalTrial f r := by
  simp only [diagonalTrial,star_sum,star_smul,site_unit_star,Complex.star_def,
    Complex.conj_ofReal]

theorem trial_left (r : I → ℝ) (i j : I) :
    diagonalTrial f r * siteUnit f i j = (r i : ℂ) • siteUnit f i j := by
  simp [diagonalTrial,Finset.sum_mul,site_unit_mul]

theorem trial_right (r : I → ℝ) (i j : I) :
    siteUnit f i j * diagonalTrial f r = (r j : ℂ) • siteUnit f i j := by
  simp [diagonalTrial,Finset.mul_sum,site_unit_mul]

theorem trial_complement (r : I → ℝ) :
    1 - diagonalTrial f r = diagonalTrial f (fun i => 1-r i) := by
  simp only [diagonalTrial,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,
    Finset.sum_sub_distrib,site_unit_sum]

theorem trial_norm (r : I → ℝ) :
    ‖diagonalTrial f r v‖ ^ 2 = ∑ i, r i ^ 2 * siteMass f v i := by
  have he : star (diagonalTrial f r) * diagonalTrial f r =
      diagonalTrial f (fun i => r i ^ 2) := by
    rw [trial_adjoint]
    conv_lhs => rhs; rw [diagonalTrial]
    simp only [Finset.mul_sum,mul_smul_comm,trial_left,smul_smul]
    simp only [diagonalTrial,sq,Complex.ofReal_mul]
  have hh := congrArg (vecForm v) he
  simp only [show ∀ x : H →L[ℂ] H, vecForm v (star x * x) = (‖x v‖ : ℂ)^2 by
    intro x
    simp [vecForm,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]] at hh
  conv_rhs at hh => rw [diagonalTrial,map_sum]
  simp only [map_smul,smul_eq_mul,mass_form] at hh
  exact_mod_cast hh

theorem trial_energy (hv : ‖v‖ = 1) (r : I → ℝ) :
    traceEnergy f v (diagonalTrial f r) = (∑ i, r i ^ 2) / Fintype.card I := by
  unfold traceEnergy
  congr 1
  apply sum_congr rfl
  intro i _
  have he := entry_form f v i i 1
  have hu : siteEntry f i i 1 = 1 := by simp [siteEntry,site_unit_mul,site_unit_sum]
  rw [hu,vecForm_one v hv] at he
  simp only [ContinuousLinearMap.one_apply,inner_self_eq_norm_sq_to_K] at he
  have hs : ∑ k, ‖siteUnit f i k v‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact he.symm
  simp only [← ContinuousLinearMap.mul_apply,trial_left,ContinuousLinearMap.smul_apply,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum,hs,mul_one]

end
end Entropy
