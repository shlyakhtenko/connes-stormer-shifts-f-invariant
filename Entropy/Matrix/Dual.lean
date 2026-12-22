import Entropy.Matrix.Infinity
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

namespace Entropy
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def intoL1 (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 1 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ 2 2 1 (constantVector μ)

theorem intoL1_ae (x : Lp ℂ 2 μ) : ⇑(intoL1 μ x) =ᵐ[μ] ⇑x := by
  have h : ⇑(intoL1 μ x) =ᵐ[μ] (fun z => constantVector μ z * x z) :=
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) (constantVector μ) x
  filter_upwards [h,constantVector_ae μ] with z hz he
  rw [hz,he,one_mul]

theorem intoL1_ext (f g : StrongDual ℂ (Lp ℂ 1 μ))
    (h : ∀ x, f (intoL1 μ x) = g (intoL1 μ x)) : f = g := by
  ext x
  refine Lp.induction (by simp) (fun y => f y = g y) ?_ ?_ (isClosed_eq f.continuous g.continuous) x
  · intro c s hs hμs
    have he : intoL1 μ (indicatorConstLp 2 hs hμs.ne c) =
        (Lp.simpleFunc.indicatorConst 1 hs hμs.ne c : Lp ℂ 1 μ) := by
      rw [Lp.simpleFunc.coe_indicatorConst]
      apply Lp.ext
      exact (intoL1_ae _).trans (indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm)
    rw [← he,h]
  · intro a b ha hb _ h₁ h₂
    rw [map_add,map_add,h₁,h₂]

theorem riesz_bound (f : StrongDual ℂ (Lp ℂ 1 μ)) (x : Lp ℂ 2 μ)
    (h : ∀ y, ⟪x,y⟫_ℂ = f (intoL1 μ y)) :
    ∀ᵐ z ∂μ, ‖x z‖ ≤ ‖f‖ := by
  have hi : Integrable (fun z => ‖x z‖ ^ 2) μ :=
    (Lp.memLp x).integrable_norm_pow (by norm_num)
  have hj := ((Lp.memLp x).integrable (by norm_num)).norm.const_mul ‖f‖
  suffices he : (fun z => ‖x z‖ ^ 2) ≤ᵐ[μ] (fun z => ‖f‖ * ‖x z‖) by
    filter_upwards [he] with z hz
    nlinarith [norm_nonneg f,norm_nonneg (x z)]
  apply ae_le_of_forall_setIntegral_le hi hj
  intro s hs _
  let y := ((Lp.memLp x).indicator hs).toLp _
  have hy : ⇑y =ᵐ[μ] s.indicator (⇑x) := MemLp.coeFn_toLp _
  have h₁ : ⟪x,y⟫_ℂ = ((∫ z in s, ‖x z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def,← integral_indicator hs,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hy] with z hz
    by_cases hzs : z ∈ s
    · rw [hz,Set.indicator_of_mem hzs,Set.indicator_of_mem hzs,inner_self_eq_norm_sq_to_K]
      simp
    · simp [hz,hzs]
  have h₂ : ‖intoL1 μ y‖ = ∫ z in s, ‖x z‖ ∂μ := by
    rw [L1.norm_eq_integral_norm,← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [intoL1_ae y,hy] with z hz he
    by_cases hzs : z ∈ s <;> simp [hz,he,hzs]
  have hh := f.le_opNorm (intoL1 μ y)
  rw [← h,h₁,Complex.norm_real,Real.norm_eq_abs,h₂] at hh
  rw [integral_const_mul]
  exact (le_abs_self _).trans hh

end
end Entropy
