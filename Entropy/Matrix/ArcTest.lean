import Entropy.Matrix.PolarSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)

variable (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)


local notation "S" => orbitStandard M ξ hc hs
local notation "C" => tomitaDifference S
local notation "A" => tomitaSum S
local notation "B" => tomitaComplement S

open MeasureTheory
open scoped ComplexConjugate

def arcTest (T : StandardSubspace H) (X : H →L[ℂ] H) (v w : H) (s : ℝ) :=
  ∫ t in -s..s, ((Real.sqrt (1-t^2))⁻¹ : ℝ) •
    ⟪w,diskSeries T (tomitaAbsolute T * X * tomitaAbsolute T) v (t : ℂ)⟫_ℂ

def arcsineRecovery (T : StandardSubspace H) : Prop :=
  ∀ (X : H →L[ℂ] H) (v w : H), Tendsto (arcTest T X v w) (𝓝[<] (1:ℝ))
    (𝓝 ((Real.pi : ℂ) * ⟪w,X ((tomitaAbsolute T ^ 4) v)⟫_ℂ))

theorem polar_arc_symmetry (b : H →L[ℂ] H) (hb : b ∈ M.commutant)
    (hsb : IsSelfAdjoint b) (y : H →L[ℂ] H) (hy : y ∈ M.commutant)
    (v w : H) (s : ℝ) (hp : 0 < s) (hl : s < 1) :
    arcTest S (polarMirror S b) v (star y ((tomitaAbsolute S ^ 4) w)) s =
      conj (arcTest S (polarMirror S b) w (y ((tomitaAbsolute S ^ 4) v)) s) := by
  let L := tomitaAbsolute S ^ 4
  let g := fun t : ℝ => ((Real.sqrt (1-t^2))⁻¹ : ℝ) •
    ⟪y (L v),polarSeries M ξ hc hs b w (t : ℂ)⟫_ℂ
  have he : conj (∫ t in -s..s, g t) = ∫ t in -s..s, conj (g (-t)) := by
    rw [intervalIntegral.integral_comp_neg (fun t => conj (g t)),neg_neg]
    rw [intervalIntegral.integral_of_le (by linarith : -s ≤ s),
      intervalIntegral.integral_of_le (by linarith : -s ≤ s),integral_conj]
  change _ = conj (∫ t in -s..s, g t)
  rw [he]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by linarith : -s ≤ s)] at ht
  have hn : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h := polar_series_commutation M ξ hc hs b hb hsb y hy v w _ hn
  dsimp only [g]
  simp only [neg_sq,Complex.ofReal_neg,Complex.real_smul, map_mul,Complex.conj_ofReal,
    inner_conj_symm]
  rw [Complex.conj_ofReal] at h
  exact congrArg (fun u : ℂ => ((Real.sqrt (1-t^2))⁻¹ : ℝ) • u) h

theorem polar_mem_of_recovery (hr : arcsineRecovery S)
    (b : H →L[ℂ] H) (hb : b ∈ M.commutant) (hsb : IsSelfAdjoint b) :
    polarMirror S b ∈ M := by
  let X := polarMirror S b
  let L := tomitaAbsolute S ^ 4
  have h (y : H →L[ℂ] H) (hy : y ∈ M.commutant) (v w : H) :
      ⟪star y (L w),X (L v)⟫_ℂ = ⟪X (L w),y (L v)⟫_ℂ := by
    have h₁ := hr X v (star y (L w))
    have h₂ := (Complex.continuous_conj.tendsto _).comp (hr X w (y (L v)))
    have he := tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs'
      exact polar_arc_symmetry M ξ hc hs b hb hsb y hy v w s hs'.1 hs'.2)
    rw [map_mul,Complex.conj_ofReal,inner_conj_symm] at he
    exact mul_left_cancel₀ (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) he
  have he (y : H →L[ℂ] H) (hy : y ∈ M.commutant) (v w : H) :
      ⟪star y w,X v⟫_ℂ = ⟪X w,y v⟫_ℂ :=
    (dense_offset_test S).induction_on₂
      (p := fun v w => ⟪star y w,X v⟫_ℂ = ⟪X w,y v⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (h y hy) v w
  apply (commutant_commutant M).le
  apply mem_commutant_iff.mpr
  intro y hy
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  have ha := he y hy v w
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at ha
  have h₀ := he 1 M.commutant.one_mem (y v) w
  rw [star_one,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply] at h₀
  exact ha.trans h₀.symm

end
end Entropy
