import Entropy.Matrix.JointTrial

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open WithLp
local notation "K" => PiLp 2 (fun _ : Option (I × I) => H)
variable (v : H) (a : ℝ)

omit [CompleteSpace H] in
theorem weighted_square (ha : 0 < a) (b c : H) :
    a⁻¹ * ‖(a : ℂ) • b - c‖ ^ 2 =
      a * ‖b‖ ^ 2 + a⁻¹ * ‖c‖ ^ 2 - 2 * (⟪c,b⟫_ℂ).re := by
  rw [norm_sub_sq (𝕜 := ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    inner_smul_left,Complex.conj_ofReal]
  change a⁻¹ * ((a * ‖b‖) ^ 2 - 2 * ((a:ℂ) * ⟪b,c⟫_ℂ).re + ‖c‖ ^ 2) = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,show (⟪b,c⟫_ℂ).re = (⟪c,b⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) b c]
  field_simp
  ring

omit [CompleteSpace H] in
theorem overlap_identity (hv : ‖v‖ = 1) (b c : H) :
    ‖v-b‖^2 + ‖v-c‖^2 = 1 + ‖v-(b+c)‖^2 - 2 * (⟪b,c⟫_ℂ).re := by
  simp only [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),inner_add_right,map_add,hv]
  linarith!

def jointError (z : K) : ℝ :=
  ‖v - z none‖ ^ 2 + a⁻¹ * ∑ i : I, ∑ k : I, ‖z (some (i,k))‖ ^ 2

omit [CompleteSpace H] in
theorem joint_error_zero :
    jointError (I := I) v a (oneSlot none v) = 0 := by
  classical
  simp [jointError,slot_apply]

theorem joint_error_eq [Nonempty I] (hv : ‖v‖ = 1) (ha : 0 < a) (x y : H →L[ℂ] H)
    (hc : ∀ i k, Commute (siteEntry f i k y) (star x)) :
    siteCost f v (a * Fintype.card I) x + siteCost f v (a⁻¹ * Fintype.card I) y =
      1 + jointError v a (jointTrial f v a x y) := by
  have hs (b c : ℝ) : b * (Fintype.card I : ℝ) * (c / Fintype.card I) = b*c := by
    field_simp
  rw [siteCost,siteCost,traceEnergy,traceEnergy,hs,hs,← entry_energy f v (star y)]
  have he := overlap_identity v hv (x v) (y v)
  rw [← exchange_pairing f v x y hc] at he
  simp only [jointError,jointTrial,probeTuple,Finset.mul_sum,weighted_square a ha,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [Complex.re_sum,Finset.mul_sum] at he
  linarith

end
end Entropy
