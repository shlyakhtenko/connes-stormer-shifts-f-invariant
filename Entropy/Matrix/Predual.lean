import Entropy.Matrix.Dual

namespace Entropy
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def integralDual (μ : Measure Ω) : Lp ℂ ∞ μ →L[ℂ] StrongDual ℂ (Lp ℂ 1 μ) :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ ∞ 1

omit [IsProbabilityMeasure μ] in
theorem integralDual_apply (x : Lp ℂ ∞ μ) (y : Lp ℂ 1 μ) :
    integralDual μ x y = ∫ z, x z * y z ∂μ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral x y

theorem integralDual_inner (x : Lp ℂ ∞ μ) (v : Lp ℂ 2 μ)
    (hv : ∀ᵐ z ∂μ, x z = conj (v z)) (w : Lp ℂ 2 μ) :
    ⟪v,w⟫_ℂ = integralDual μ x (intoL1 μ w) := by
  rw [L2.inner_def,integralDual_apply]
  apply integral_congr_ae
  filter_upwards [hv,intoL1_ae w] with z h e
  simp [h,e,mul_comm]

theorem integralDual_onto : Function.Surjective (integralDual μ) := by
  intro f
  let v := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm (f.comp (intoL1 μ))
  have h (w : Lp ℂ 2 μ) : ⟪v,w⟫_ℂ = f (intoL1 μ w) := InnerProductSpace.toDual_symm_apply
  have hv := memLp_top_of_bound (Lp.aestronglyMeasurable v) ‖f‖ (riesz_bound f v h)
  let x := star (hv.toLp v)
  have he : ∀ᵐ z ∂μ, x z = conj (v z) := by
    filter_upwards [Lp.coeFn_star (hv.toLp v),hv.coeFn_toLp] with z a b
    simp [x,a,b]
  exact ⟨x,intoL1_ext _ _ (fun w => (integralDual_inner x v he w).symm.trans (h w))⟩

theorem integralDual_norm (x : Lp ℂ ∞ μ) : ‖integralDual μ x‖ = ‖x‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    rw [integralDual_apply,L1.norm_eq_integral_norm,← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun z => norm_nonneg _) (((Lp.memLp y).integrable le_rfl).norm.const_mul ‖x‖) ?_)
    filter_upwards [ess_bound x] with z h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · have hx : MemLp (⇑x) 2 μ := (Lp.memLp x).mono_exponent le_top
    let v := star (hx.toLp x)
    have hv : ∀ᵐ z ∂μ, x z = conj (v z) := by
      filter_upwards [Lp.coeFn_star (hx.toLp x),hx.coeFn_toLp] with z a b
      simp [v,a,b]
    apply ess_le _ _ (norm_nonneg _)
    filter_upwards [hv,riesz_bound _ v (integralDual_inner x v hv)] with z h e
    simpa only [h,Complex.norm_conj] using e

def integralEquiv (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Lp ℂ ∞ μ ≃ₗᵢ[ℂ] StrongDual ℂ (Lp ℂ 1 μ) where
  toLinearEquiv := LinearEquiv.ofBijective (integralDual μ).toLinearMap
    ⟨(show Isometry (integralDual μ) from
      AddMonoidHomClass.isometry_of_norm (integralDual μ) integralDual_norm).injective,
      integralDual_onto⟩
  norm_map' := integralDual_norm

def functionPredual (μ : Measure Ω) [IsProbabilityMeasure μ] :
    StrongDual ℂ (Lp ℂ 1 μ) ≃ₗᵢ[ℂ] (boundedAlgebra μ).carrier :=
  (integralEquiv μ).symm

theorem function_normal (x y : Lp ℂ 2 μ) : ∃ w : Lp ℂ 1 μ, ∀ a : boundedAlgebra μ,
    ⟪x,(multiplicationModel (boundedFunctions μ)).act a y⟫_ℂ = (functionPredual μ).symm a w :=
  multiplication_normal (boundedFunctions μ) (functionPredual μ) integralDual_apply x y

end
end Entropy
