import Entropy.Matrix.CostGradient

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

variable (v : H)

variable (z : Matrix I I ℂ) (hz : ∀ i j, (star z * z) i j = siteTrace I (single i j 1))
  (t : ℝ)


theorem quadratic_direction {q r : ℝ} (hq : 0 ≤ q)
    (h : ∀ c : ℝ, 2*(c*r) ≤ c^2*q) : r = 0 := by
  have hp : 0 < q+1 := by positivity
  have he := h (2*r/(q+1))
  field_simp at he
  nlinarith

theorem cost_quadratic_scale (x : H →L[ℂ] H) (c : ℝ) :
    costQuadratic f v t ((c:ℂ) • x) = c ^ 2 * costQuadratic f v t x := by
  simp only [costQuadratic,traceEnergy,star_smul,Complex.star_def,Complex.conj_ofReal,
    ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,← Finset.mul_sum]
  ring

include hz in
theorem cost_stationary (ht : 0 ≤ t) (B : VonNeumannAlgebra H)
    (b : H →L[ℂ] H) (hb : b ∈ B) :
    siteInf f v B t = siteCost f v t b ↔ ∀ x ∈ B, costGradient f v z t b x = 0 := by
  have hq (x : H →L[ℂ] H) : 0 ≤ costQuadratic f v t x :=
    add_nonneg (sq_nonneg _) (mul_nonneg ht (trace_energy_nonneg f v _))
  constructor
  · intro he
    have hr (x : H →L[ℂ] H) (hx : x ∈ B) : (costGradient f v z t b x).re = 0 := by
      apply quadratic_direction (hq x)
      intro c
      have hu := site_inf_le f v B ht _ (B.add_mem hb (B.toStarSubalgebra.smul_mem hx (c:ℂ)))
      rw [he,cost_variation f v z hz,cost_quadratic_scale,map_smul,smul_eq_mul,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hu
      linarith
    intro x hx
    apply Complex.ext
    · exact hr x hx
    · have hi := hr _ (B.toStarSubalgebra.smul_mem hx Complex.I)
      simpa using hi
  · intro h
    refine le_antisymm (site_inf_le f v B ht b hb) (le_site_inf f v B fun x hx => ?_)
    have he := cost_variation f v z hz t b (x-b)
    rw [add_sub_cancel,h _ (B.sub_mem hx hb),Complex.zero_re,mul_zero,sub_zero] at he
    rw [he]
    exact le_add_of_nonneg_right (hq _)

end
end Entropy
