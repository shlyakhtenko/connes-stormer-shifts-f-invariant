import Entropy.Matrix.ExchangeEnergy

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

omit [CompleteSpace H] in
theorem weighted_pair {a : ℝ} (ha : 0 < a) (u w : H) :
    2 * (⟪u,w⟫_ℂ).re ≤ a * ‖w‖ ^ 2 + a⁻¹ * ‖u‖ ^ 2 := by
  have hh := (Complex.re_le_norm ⟪u,w⟫_ℂ).trans (norm_inner_le_norm u w)
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add,← mul_assoc a a⁻¹,mul_inv_cancel₀ ha.ne']
  nlinarith [mul_le_mul_of_nonneg_left hh ha.le,sq_nonneg (a*‖w‖-‖u‖)]

omit [CompleteSpace H] in
theorem overlap_defect (v u w : H) (hv : ‖v‖ = 1) :
    1 ≤ ‖v-u‖ ^ 2 + ‖v-w‖ ^ 2 + 2*(⟪u,w⟫_ℂ).re := by
  have h := sq_nonneg ‖v-(u+w)‖
  rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),inner_add_right,map_add,hv] at h
  rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),hv]
  linarith!

theorem exchange_bound (v : H) {a : ℝ} (ha : 0 < a) (x y : H →L[ℂ] H)
    (hc : ∀ i k, Commute (siteEntry f i k y) (star x)) :
    2 * (⟪x v,y v⟫_ℂ).re ≤
      a * (∑ i, ∑ k, ‖star x (siteUnit f i k v)‖ ^ 2) +
      a⁻¹ * (∑ i, ∑ k, ‖star y (siteUnit f i k v)‖ ^ 2) := by
  rw [← exchange_pairing f v x y hc,← entry_energy f v (star y)]
  simp only [Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun k _ => weighted_pair ha _ _

variable [Nonempty I] {A N : VonNeumannAlgebra H} (hf : representsFactor A f)
  (v : H) (hv : ‖v‖ = 1)

include hf hv in
theorem complementary_cost {a : ℝ} (ha : 0 < a) (x y : H →L[ℂ] H)
    (hx : x ∈ A ⊔ N) (hy : y ∈ A ⊔ (A ⊔ N).commutant) :
    1 ≤ siteCost f v (a * Fintype.card I) x + siteCost f v (a⁻¹ * Fintype.card I) y := by
  have hc : ∀ i k, Commute (siteEntry f i k y) (star x) := by
    intro i k
    have hm : A ≤ (A ⊔ N).commutant.commutant := by rw [commutant_commutant]; exact le_sup_left
    have he := entry_mem_conditioning f hf hm i k y hy
    exact (mem_commutant_iff.mp he _ ((A ⊔ N).toStarSubalgebra.star_mem' hx)).symm
  have h := (overlap_defect v (x v) (y v) hv).trans
    (add_le_add le_rfl (exchange_bound f v ha x y hc))
  have hs (b c : ℝ) : b * (Fintype.card I : ℝ) * (c / Fintype.card I) = b*c := by
    field_simp
  rw [siteCost,siteCost,traceEnergy,traceEnergy,hs,hs]
  linarith

include hf hv in
theorem complementary_inf {a : ℝ} (ha : 0 < a) (N : VonNeumannAlgebra H) :
    1 ≤ siteInf f v (A ⊔ N) (a * Fintype.card I) +
      siteInf f v (A ⊔ (A ⊔ N).commutant) (a⁻¹ * Fintype.card I) := by
  rw [← sub_le_iff_le_add]
  apply le_site_inf
  intro x hx
  rw [sub_le_comm]
  apply le_site_inf
  intro y hy
  exact sub_le_iff_le_add'.mpr (complementary_cost f hf v hv ha x y hx hy)

end
end Entropy
