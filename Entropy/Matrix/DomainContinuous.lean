import Entropy.Matrix.DomainAction
import Entropy.Matrix.OrbitBlocks
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
namespace Entropy
open MeasureTheory Finset
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
local notation "Ω" => Multiplicative ℤ → Bool

local instance : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
def domainBase (M : AlgebraData) : AlgebraData where
  carrier := C(Ω,M.carrier)
  algebra := inferInstance
  order := CStarAlgebra.spectralOrder _
  starOrder := CStarAlgebra.spectralOrderedRing _

abbrev domainEval {M : AlgebraData} (a : domainBase M) : C(Ω,M.carrier) := a
variable {M : AlgebraData} (τ : M →L[ℂ] ℂ)

def domainConst (M : AlgebraData) : M →⋆ₐ[ℂ] (domainBase M) where
  toFun a := ContinuousMap.const _ a
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem domain_integrable (a : domainBase M) :
    Integrable (fun x => τ (domainEval a x)) domainLaw :=
  (τ.continuous.comp (domainEval a).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def domainIntegral : domainBase M →ₗ[ℂ] ℂ where
  toFun a := ∫ x, τ (domainEval a x) ∂domainLaw
  map_add' a b := by
    change (∫ x, τ (domainEval a x + domainEval b x) ∂domainLaw) = _
    simp only [map_add,integral_add (domain_integrable τ a) (domain_integrable τ b)]
  map_smul' c a := by
    change (∫ x, τ (c • domainEval a x) ∂domainLaw) = c • _
    simp only [map_smul,integral_smul]

def domainState (hp : ∀ a, 0 ≤ τ (star a * a)) : domainBase M →ₚ[ℂ] ℂ where
  toLinearMap := domainIntegral τ
  monotone' := by
    intro a b h
    change domainIntegral τ a ≤ domainIntegral τ b
    rw [← sub_nonneg,← map_sub]
    obtain ⟨c,hc⟩ := star_factor (sub_nonneg.mpr h)
    rw [hc]
    change 0 ≤ ∫ x, τ (star (domainEval c x) * domainEval c x) ∂domainLaw
    exact integral_nonneg (fun x => hp _)

theorem domain_integral_const (a : M) : domainIntegral τ (domainConst M a) = τ a := by
  change (∫ _ : Ω, τ a ∂domainLaw) = _
  simp

theorem domain_integral_trace (ht : ∀ a b, τ (a*b) = τ (b*a)) (a b : domainBase M) :
    domainIntegral τ (a*b) = domainIntegral τ (b*a) := by
  change (∫ x, τ (domainEval a x*domainEval b x) ∂domainLaw) = ∫ x, τ (domainEval b x*domainEval a x) ∂domainLaw
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => ht _ _)

variable {ι : Type} [DecidableEq ι] (i : ι) (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))

def domainShiftMap (g : FreeGroup ι) (a : C(Ω,M.carrier)) : C(Ω,M.carrier) :=
  letI := domainAction i
  ⟨fun x => α g (a (g⁻¹ • x)),(StarAlgEquiv.isometry (α g)).continuous.comp (a.continuous.comp
    (continuous_pi fun j => continuous_apply ((domainMap i g⁻¹)⁻¹ * j)))⟩

theorem domain_shift_mul (g h : FreeGroup ι) (a : C(Ω,M.carrier)) :
    domainShiftMap i α (g*h) a = domainShiftMap i α g (domainShiftMap i α h a) := by
  letI := domainAction i
  apply ContinuousMap.ext
  intro x
  change α (g*h) (a ((g*h)⁻¹ • x)) = α g (α h (a (h⁻¹ • g⁻¹ • x)))
  rw [mul_inv_rev,mul_smul,map_mul]
  rfl

theorem domain_shift_one (a : C(Ω,M.carrier)) : domainShiftMap i α 1 a = a := by
  letI := domainAction i
  apply ContinuousMap.ext
  intro x
  change α 1 (a ((1 : FreeGroup ι)⁻¹ • x)) = a x
  rw [inv_one,one_smul,map_one]
  rfl

def domainShift : FreeGroup ι →* (domainBase M ≃⋆ₐ[ℂ] domainBase M) where
  toFun g := {
    toFun := domainShiftMap i α g
    invFun := domainShiftMap i α g⁻¹
    left_inv := fun a => by rw [← domain_shift_mul,inv_mul_cancel,domain_shift_one]
    right_inv := fun a => by rw [← domain_shift_mul,mul_inv_cancel,domain_shift_one]
    map_mul' := fun a b => ContinuousMap.ext fun x => map_mul (α g) _ _
    map_add' := fun a b => ContinuousMap.ext fun x => map_add (α g) _ _
    map_smul' := fun c a => ContinuousMap.ext fun x => map_smul (α g) c _
    map_star' := fun a => ContinuousMap.ext fun x => map_star (α g) _ }
  map_one' := StarAlgEquiv.ext (domain_shift_one i α)
  map_mul' g h := StarAlgEquiv.ext (domain_shift_mul i α g h)

theorem domain_integral_shift (hi : ∀ g a, τ (α g a) = τ a) (g : FreeGroup ι) (a : domainBase M) :
    domainIntegral τ (domainShift i α g a) = domainIntegral τ a := by
  letI := domainAction i
  have h := domain_preserves i g⁻¹
  change (∫ x, τ (α g (domainEval a (g⁻¹ • x))) ∂domainLaw) = ∫ x, τ (domainEval a x) ∂domainLaw
  simp only [hi]
  exact (integral_map h.measurable.aemeasurable
    ((τ.continuous.comp (domainEval a).continuous).aestronglyMeasurable)).symm.trans (by rw [h.map_eq]; rfl)
end
end Entropy
