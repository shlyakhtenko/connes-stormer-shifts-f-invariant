import Mathlib.Analysis.CStarAlgebra.Hom
import Entropy.Matrix.NormalShift

namespace Entropy
noncomputable section
open Complex
set_option maxHeartbeats 1000000
variable {A : Type} [CStarAlgebra A] {a : A}

def imagRes (a : A) := Ring.inverse (algebraMap ℂ A I - a)

theorem imag_dist (ha : IsSelfAdjoint a) {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    1 ≤ ‖I-z‖ := by
  rw [ha.mem_spectrum_eq_re hz]
  have h : 1 ≤ ‖I - (z.re : ℂ)‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp
    nlinarith [sq_nonneg z.re]
  nlinarith [norm_nonneg (I - (z.re : ℂ))]

theorem imag_unit (ha : IsSelfAdjoint a) : IsUnit (algebraMap ℂ A I - a) := by
  by_contra h
  have hh := imag_dist ha (spectrum.mem_iff.mpr h)
  simp at hh
  linarith

theorem imag_norm (ha : IsSelfAdjoint a) : ‖imagRes a‖ ≤ 1 := by
  have hne (z : ℂ) (hz : z ∈ spectrum ℂ a) : I-z ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (imag_dist ha hz))
  have hn := ha.isStarNormal
  have he : cfc (fun z : ℂ => (I-z)⁻¹) a = imagRes a := by
    rw [cfc_inv (fun z => I-z) a hne (by fun_prop) hn,
      cfc_sub (fun _ => I) (fun z => z) a, cfc_const I a hn]
    change Ring.inverse (algebraMap ℂ A I - cfc (id : ℂ → ℂ) a) = _
    rw [cfc_id ℂ a hn]
    rfl
  rw [← he]
  refine norm_cfc_le zero_le_one fun z hz => ?_
  dsimp only
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (imag_dist ha hz)

variable {B : Type} [CStarAlgebra B]
theorem imag_map (π : A →⋆ₐ[ℂ] B) (ha : IsSelfAdjoint a) :
    π (imagRes a) = imagRes (π a) := by
  have he := congrArg π (Ring.inverse_mul_cancel _ (imag_unit ha))
  rw [map_mul,map_sub,map_one] at he
  erw [π.commutes I] at he
  have h := imag_unit (ha.map π)
  unfold imagRes
  rw [← one_mul (Ring.inverse (algebraMap ℂ B I - π a)), ← he, mul_assoc, Ring.mul_inverse_cancel _ h, mul_one]

theorem imag_difference {b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    imagRes a - imagRes b = imagRes a * (a-b) * imagRes b := by
  let i := algebraMap ℂ A I
  have h : a - b = (i-b) - (i-a) := by abel
  have h₁ : imagRes a * (i-a) = 1 := Ring.inverse_mul_cancel _ (imag_unit ha)
  have h₂ : (i-b) * imagRes b = 1 := Ring.mul_inverse_cancel _ (imag_unit hb)
  rw [h,mul_sub,sub_mul,h₁,one_mul,mul_assoc,h₂,mul_one]

open Filter Topology
theorem imag_strong {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hs : IsSelfAdjoint T) {L : Filter J}
    {u : J → H →L[ℂ] H} (hu : ∀ j, IsSelfAdjoint (u j))
    (h : ∀ x, Tendsto (fun j => u j x) L (𝓝 (T x))) (x : H) :
    Tendsto (fun j => imagRes (u j) x) L (𝓝 (imagRes T x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp (h (imagRes T x)) ε hε] with j hj
  rw [dist_eq_norm,← ContinuousLinearMap.sub_apply,imag_difference (hu j) hs]
  rw [dist_eq_norm,← ContinuousLinearMap.sub_apply] at hj
  refine lt_of_le_of_lt ((imagRes (u j)).le_opNorm ((u j - T) (imagRes T x))) ?_
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (imag_norm (hu j))) hj

end
end Entropy
