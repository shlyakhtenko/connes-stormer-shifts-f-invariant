import Entropy.Matrix.Concrete
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

namespace Entropy
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
local notation "L" => Lp ℂ ∞ μ

theorem ess_bound (x : L) : ∀ᵐ z ∂μ, ‖x z‖ ≤ ‖x‖ := by
  filter_upwards [enorm_ae_le_eLpNormEssSup x μ] with z h
  rw [← eLpNorm_exponent_top,← Lp.enorm_def] at h
  simpa using ENNReal.toReal_mono (enorm_ne_top) h

theorem ess_le (x : L) (c : ℝ) (hc : 0 ≤ c) (h : ∀ᵐ z ∂μ, ‖x z‖ ≤ c) : ‖x‖ ≤ c := by
  rw [Lp.norm_def,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound h)).trans (ENNReal.toReal_ofReal hc).le

local instance linftyMul : Mul L := ⟨fun x y => (x • y : L)⟩
variable [IsProbabilityMeasure μ]
local instance linftyOne : One L := ⟨(memLp_const (1 : ℂ)).toLp _⟩

omit [IsProbabilityMeasure μ] in
theorem ess_product (x y : L) : ⇑(x * y) =ᵐ[μ] (fun z => x z * y z) :=
  Lp.coeFn_lpSMul (r := ∞) x y

theorem ess_unit : ⇑(1 : L) =ᵐ[μ] (fun _ => 1) := MemLp.coeFn_toLp _

local instance linftyRing : NormedCommRing L where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le x y := Lp.norm_smul_le (r := ∞) x y
  mul_assoc x y z := by
    apply Lp.ext
    filter_upwards [ess_product (x*y) z,ess_product x (y*z),ess_product x y,ess_product y z]
      with t a b c d
    rw [a,b,c,d,mul_assoc]
  mul_comm x y := by
    apply Lp.ext
    filter_upwards [ess_product x y,ess_product y x] with t a b
    rw [a,b,mul_comm]
  one_mul x := by
    apply Lp.ext
    filter_upwards [ess_product 1 x,ess_unit (μ := μ)] with t a b
    rw [a,b,one_mul]
  mul_one x := by
    apply Lp.ext
    filter_upwards [ess_product x 1,ess_unit (μ := μ)] with t a b
    rw [a,b,mul_one]
  left_distrib x y z := Lp.add_smul (r := ∞) x y z
  right_distrib x y z := Lp.smul_add (r := ∞) x y z
  zero_mul x := by
    apply Lp.ext
    filter_upwards [ess_product 0 x,Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := μ)] with t h e
    rw [h,e,Pi.zero_apply,zero_mul]
  mul_zero x := by
    apply Lp.ext
    filter_upwards [ess_product x 0,Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := μ)] with t h e
    rw [h,e,Pi.zero_apply,mul_zero]

local instance linftyStar : StarRing L where
  star_involutive x := star_star x
  star_mul x y := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (x*y),ess_product x y,ess_product (star y) (star x),
      Lp.coeFn_star x,Lp.coeFn_star y] with t a b c d e
    simp only [a,b,c,d,e,Pi.star_apply,star_mul]
  star_add x y := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (x+y),Lp.coeFn_add x y,Lp.coeFn_add (star x) (star y),
      Lp.coeFn_star x,Lp.coeFn_star y] with z h a b c d
    simp only [h,Pi.star_apply,a,b,Pi.add_apply,c,d,star_add]

local instance linftyStarModule : StarModule ℂ L where
  star_smul c x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (c • x),Lp.coeFn_smul c x,
      Lp.coeFn_smul (star c) (star x),Lp.coeFn_star x] with z h a b d
    simp only [h,a,b,d,Pi.star_apply,Pi.smul_apply,star_smul]

local instance linftyAlg : Algebra ℂ L :=
  Algebra.ofModule (fun c x y => by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (x*y),ess_product x y,ess_product (c • x) y,
      Lp.coeFn_smul c x] with t a b d e
    simp only [a,b,d,e,Pi.smul_apply,smul_mul_assoc])
    (fun c x y => by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c (x*y),ess_product x y,ess_product x (c • y),
        Lp.coeFn_smul c y] with t a b d e
      simp only [a,b,d,e,Pi.smul_apply,mul_smul_comm])

local instance linftyNormed : NormedAlgebra ℂ L where
  norm_smul_le := norm_smul_le

theorem ess_cstar (x : L) : ‖x‖ * ‖x‖ ≤ ‖star x * x‖ := by
  have h : ‖x‖ ≤ Real.sqrt ‖star x * x‖ := by
    apply ess_le _ _ (Real.sqrt_nonneg _)
    filter_upwards [ess_bound (star x * x),ess_product (star x) x,Lp.coeFn_star x] with t a b c
    rw [b,c,Pi.star_apply,CStarRing.norm_star_mul_self] at a
    exact Real.le_sqrt_of_sq_le (by rwa [sq])
  nlinarith [Real.sq_sqrt (norm_nonneg (star x * x)),norm_nonneg x]

local instance linftyCStar : CStarAlgebra L where
  norm_mul_self_le := ess_cstar

def boundedAlgebra (μ : Measure Ω) [IsProbabilityMeasure μ] : AlgebraData where
  carrier := Lp ℂ ∞ μ
  algebra := linftyCStar
  order := CStarAlgebra.spectralOrder _
  starOrder := CStarAlgebra.spectralOrderedRing _

def boundedFunctions (μ : Measure Ω) [IsProbabilityMeasure μ] :
    FunctionAlgebra μ (boundedAlgebra μ) where
  rep := LinearEquiv.refl ℂ _
  unit := ess_unit
  mul := ess_product
  adj _ := rfl

end
end Entropy
