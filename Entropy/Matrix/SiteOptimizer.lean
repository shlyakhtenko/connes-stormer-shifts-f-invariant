import Entropy.Matrix.DiagonalTrial

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

variable (v : H)

def optimalWeight (d p t : ℝ) := d*p/(t+d*p)

theorem weight_lt_one {d p t : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (ht : 0 < t) :
    optimalWeight d p t < 1 := by
  unfold optimalWeight
  rw [div_lt_iff₀ (by positivity),one_mul]
  linarith

theorem weight_eq {d p t : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (ht : 0 < t) :
    (1 - optimalWeight d p t)*p = t * (optimalWeight d p t * d⁻¹) := by
  unfold optimalWeight
  have h : 0 < t+d*p := by positivity
  field_simp
  ring

def siteOptimizer (t : ℝ) :=
  diagonalTrial f (fun i => optimalWeight (Fintype.card I) (siteMass f v i) t)

theorem optimizer_mem {A : VonNeumannAlgebra H} (hf : representsFactor A f) (t : ℝ) :
    siteOptimizer f v t ∈ A :=
  A.toStarSubalgebra.sum_mem fun i _ =>
    A.toStarSubalgebra.smul_mem (unit_mem_factor f hf i i) _

theorem trial_cost (hv : ‖v‖ = 1) (r : I → ℝ) (t : ℝ) :
    siteCost f v t (diagonalTrial f r) =
      ∑ i, ((1-r i)^2 * siteMass f v i + t * (r i ^ 2 / Fintype.card I)) := by
  rw [siteCost,trial_adjoint,trial_energy f v hv,show v - diagonalTrial f r v =
    diagonalTrial f (fun i => 1-r i) v by rw [← trial_complement]; rfl]
  simp only [trial_norm,Finset.sum_div,Finset.mul_sum,Finset.sum_add_distrib]

theorem optimizer_value [Nonempty I] (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) :
    siteCost f v t (siteOptimizer f v t) =
      ∑ i, siteMass f v i * (1-optimalWeight (Fintype.card I) (siteMass f v i) t) := by
  rw [siteOptimizer,trial_cost f v hv]
  apply sum_congr rfl
  intro i _
  have he := weight_eq (show 0 < (Fintype.card I : ℝ) by positivity)
    (show 0 ≤ siteMass f v i from sq_nonneg _) ht
  rw [div_eq_mul_inv]
  linear_combination -(optimalWeight (Fintype.card I) (siteMass f v i) t) * he

end
end Entropy
