import Entropy.Matrix.BoundedCommutant
import Entropy.Matrix.ArcTest
import Entropy.Matrix.ArcPhaseContinuous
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

theorem arcPhase_conj_neg (r t : ℝ) : conj (arcPhase r (-t)) = arcPhase r t := by
  have h : arcLog (-t) = -arcLog t := by simp [arcLog, sub_eq_add_neg, add_comm]
  simp [arcPhase, h, ← Complex.exp_conj]

def phaseTest (r : ℝ) (T : StandardSubspace H) (X : H →L[ℂ] H) (v w : H) (s : ℝ) :=
  ∫ t in -s..s, arcPhase r t * ( ((Real.sqrt (1-t^2))⁻¹ : ℝ) •
    ⟪w,diskSeries T (tomitaAbsolute T * X * tomitaAbsolute T) v (t : ℂ)⟫_ℂ)

theorem polar_phase_symmetry (r : ℝ) (b : H →L[ℂ] H) (hb : b ∈ M.commutant)
    (hsb : IsSelfAdjoint b) (y : H →L[ℂ] H) (hy : y ∈ M.commutant)
    (v w : H) (s : ℝ) (hp : 0 < s) (hl : s < 1) :
    phaseTest r S (polarMirror S b) v (star y ((tomitaAbsolute S ^ 4) w)) s =
      conj (phaseTest r S (polarMirror S b) w (y ((tomitaAbsolute S ^ 4) v)) s) := by
  let L := tomitaAbsolute S ^ 4
  let g := fun t : ℝ => arcPhase r t * ( ((Real.sqrt (1-t^2))⁻¹ : ℝ) •
    ⟪y (L v),polarSeries M ξ hc hs b w (t : ℂ)⟫_ℂ)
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
    inner_conj_symm, arcPhase_conj_neg]
  rw [Complex.conj_ofReal] at h
  apply congrArg (fun u : ℂ => arcPhase r t * u)
  exact congrArg (fun u : ℂ => ((Real.sqrt (1-t^2))⁻¹ : ℝ) • u) h

theorem phaseMoment_real (r : ℝ) : conj (phaseMoment r 0) = phaseMoment r 0 := by
  have h : conj (phaseMoment r 0) = ∫ t in (-1:ℝ)..1, conj (phaseDensity r 0 (-t)) := by
    rw [intervalIntegral.integral_comp_neg (fun t => conj (phaseDensity r 0 t)),neg_neg]
    unfold phaseMoment
    rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),integral_conj]
  rw [h]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [phaseDensity, map_mul, arcPhase_conj_neg, Complex.conj_ofReal, arcDensity,
    pow_zero, arcF, neg_sq]

def phaseRecovery (T : StandardSubspace H) (r : ℝ) : Prop :=
  ∀ (X : H →L[ℂ] H) (v w : H), Tendsto (phaseTest r T X v w) (𝓝[<] (1:ℝ))
    (𝓝 (phaseMoment r 0 * ⟪w,(modularPhase T (-r) * X * modularPhase T r)
      ((tomitaAbsolute T ^ 4) v)⟫_ℂ))

variable (r : ℝ)
local notation "U" => modularPhase S (-r)
local notation "V" => modularPhase S r

theorem phase_mem_of_recovery (hn : phaseMoment r 0 ≠ 0) (hr : phaseRecovery S r)
    (b : H →L[ℂ] H) (hb : b ∈ M.commutant) (hsb : IsSelfAdjoint b) :
    U * polarMirror S b * V ∈ M := by
  let X := U * polarMirror S b * V
  let L := tomitaAbsolute S ^ 4
  have h (y : H →L[ℂ] H) (hy : y ∈ M.commutant) (v w : H) :
      ⟪star y (L w),X (L v)⟫_ℂ = ⟪X (L w),y (L v)⟫_ℂ := by
    have h₁ := hr (polarMirror S b) v (star y (L w))
    have h₂ := (Complex.continuous_conj.tendsto _).comp (hr (polarMirror S b) w (y (L v)))
    have he := tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs'
      exact polar_phase_symmetry M ξ hc hs r b hb hsb y hy v w s hs'.1 hs'.2)
    rw [map_mul,phaseMoment_real,inner_conj_symm] at he
    exact mul_left_cancel₀ hn he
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

theorem phase_inclusion (hn : phaseMoment r 0 ≠ 0) (hr : phaseRecovery S r) {b : H →L[ℂ] H} (hb : b ∈ M.commutant) :
    U * polarMirror S b * V ∈ M := by
  let z : M.commutant.toStarSubalgebra := ⟨b,hb⟩
  let u := realPart z
  let v := imaginaryPart z
  have e : u.val.val + Complex.I • v.val.val = b :=
    congrArg Subtype.val (realPart_add_I_smul_imaginaryPart z)
  have h (a : selfAdjoint M.commutant.toStarSubalgebra) : U * polarMirror S a.val.val * V ∈ M :=
    phase_mem_of_recovery M ξ hc hs r hn hr _ a.val.property (congrArg Subtype.val a.property.star_eq)
  have he : polarMirror S b = polarMirror S u.val.val +
      (-Complex.I) • polarMirror S v.val.val := by
    rw [← e]
    ext w
    change polarJ S (u.val.val (polarJ S w) + Complex.I • v.val.val (polarJ S w)) = _
    rw [map_add,map_smulₛₗ,Complex.conj_I]
    rfl
  rw [he, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  exact M.toStarSubalgebra.add_mem (h u) (M.toStarSubalgebra.smul_mem (h v) _)

theorem phase_normalizes_of_recovery (hn : phaseMoment r 0 ≠ 0) (hr : phaseRecovery S r)
    {x : H →L[ℂ] H} (hx : x ∈ M) : U * x * V ∈ M := by
  have h := phase_inclusion M ξ hc hs r hn hr ((bounded_tomita_commutant M ξ hc hs x).mpr hx)
  simpa only [polar_mirror_invol] using h

theorem phase_normalizes_of_local_recovery (hr : ∀ᶠ t : ℝ in 𝓝 0, phaseRecovery S t)
    {x : H →L[ℂ] H} (hx : x ∈ M) : U * x * V ∈ M := by
  have ht : Tendsto (fun n : ℕ => r / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,⟨hn,hrec⟩,hn'⟩ := ((ht.eventually (phaseMoment_near_zero.and hr)).and
    (eventually_gt_atTop 0)).exists
  let t := r / (n : ℝ)
  have h (k : ℕ) : modularPhase S (-((k:ℝ)*t)) * x * modularPhase S ((k:ℝ)*t) ∈ M := by
    induction k with
    | zero => simpa [modularPhase_zero] using hx
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, neg_add_rev, modularPhase_add, modularPhase_add S ((k:ℝ)*t) t]
      simpa only [mul_assoc] using phase_normalizes_of_recovery M ξ hc hs t hn hrec ih
  have he : (n:ℝ)*t = r := mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
  simpa only [he] using h n
end
end Entropy
