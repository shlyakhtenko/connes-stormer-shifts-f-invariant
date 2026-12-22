import Entropy.Matrix.Action
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder

namespace Entropy
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {M : AlgebraData}

structure FunctionAlgebra (M : AlgebraData) where
  rep : M ≃ₗ[ℂ] Lp ℂ ∞ μ
  unit : rep 1 =ᵐ[μ] (fun _ => 1)
  mul : ∀ x y, rep (x * y) =ᵐ[μ] (fun z => rep x z * rep y z)
  adj : ∀ x, rep (star x) = star (rep x)

def constantVector : Lp ℂ 2 μ := (memLp_const (1 : ℂ)).toLp _

theorem constantVector_ae : constantVector μ =ᵐ[μ] (fun _ => 1) :=
  MemLp.coeFn_toLp _

def complexConjugation : Lp ℂ 2 μ →ₗ⋆[ℂ] Lp ℂ 2 μ where
  toFun := star
  map_add' x y := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (x+y),Lp.coeFn_add x y,Lp.coeFn_add (star x) (star y),
      Lp.coeFn_star x,Lp.coeFn_star y] with z h a b c d
    simp only [h,Pi.star_apply,a,b,Pi.add_apply,c,d,star_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (c • x),Lp.coeFn_smul c x,
      Lp.coeFn_smul (conj c) (star x),Lp.coeFn_star x] with z h a b d
    simp [h,a,b,d]

variable {μ} (r : FunctionAlgebra μ M)

def multiplyL2 : M →ₗ[ℂ] Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderₗ μ ∞ 2 2).comp r.rep.toLinearMap

omit [IsProbabilityMeasure μ] in
theorem multiplyL2_ae (a : M) (x : Lp ℂ 2 μ) :
    multiplyL2 r a x =ᵐ[μ] fun z => r.rep a z * x z :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (r.rep a) x

theorem vector_state (a : M) :
    ⟪constantVector μ,multiplyL2 r a (constantVector μ)⟫_ℂ = ∫ z, r.rep a z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [constantVector_ae μ,multiplyL2_ae r a (constantVector μ)] with z h e
  simp [e,h]

def multiplicationModel : ModularModel M (Lp ℂ 2 μ) where
  ξ := constantVector μ
  norm := by
    rw [L2.inner_def]
    calc
      _ = ∫ _ : Ω, (1 : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [constantVector_ae μ] with z h
        simp [h]
      _ = 1 := by simp
  act := multiplyL2 r
  one x := by
    apply Lp.ext
    filter_upwards [multiplyL2_ae r 1 x,r.unit] with z h e
    simp [h,e]
  mul a b x := by
    apply Lp.ext
    filter_upwards [multiplyL2_ae r (a*b) x,r.mul a b,multiplyL2_ae r b x,
      multiplyL2_ae r a (multiplyL2 r b x)] with z h e f g
    simp [h,e,f,g,mul_assoc]
  adjoint a x y := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [multiplyL2_ae r (star a) y,multiplyL2_ae r a x,
      Lp.coeFn_star (r.rep a)] with z h e f
    simp [h,e,r.adj,f,mul_comm,mul_left_comm]
  J := complexConjugation μ
  invol x := star_star x
  anti x y := by
    change ⟪star x,star y⟫_ℂ = _
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star x,Lp.coeFn_star y] with z h e
    simp [h,e,mul_comm]
  fixed := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (constantVector μ),constantVector_ae μ] with z h e
    change (star (constantVector μ)) z = _
    simp [h,e]
  commute a b x := by
    change multiplyL2 r a (star (multiplyL2 r b (star x))) =
      star (multiplyL2 r b (star (multiplyL2 r a x)))
    apply Lp.ext
    have he (v : Lp ℂ 2 μ) : ⇑(star (multiplyL2 r b (star v)) : Lp ℂ 2 μ) =ᵐ[μ]
        fun z => conj (r.rep b z) * v z := by
      filter_upwards [Lp.coeFn_star (multiplyL2 r b (star v)),multiplyL2_ae r b (star v),
        Lp.coeFn_star v] with z h e f
      simp [h,e,f]
    filter_upwards [multiplyL2_ae r a (star (multiplyL2 r b (star x))),he x,
      he (multiplyL2 r a x),multiplyL2_ae r a x] with z h e f g
    simp [h,e,f,g,mul_left_comm]

end
end Entropy
