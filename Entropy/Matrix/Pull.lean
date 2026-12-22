import Entropy.Matrix.Predual

namespace Entropy
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
variable {Ω G : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Group G] [MulAction G Ω] (mp : ∀ g : G, MeasurePreserving (fun z : Ω => g • z) μ μ)

attribute [local instance] linftyMul linftyOne linftyRing linftyStar linftyStarModule linftyAlg linftyNormed linftyCStar
local notation "B" => Lp ℂ ∞ μ
def pull (g : G) : B →ₗ[ℂ] B := Lp.compMeasurePreservingₗ ℂ _ (mp g⁻¹)

theorem pull_ae (g : G) (x : B) :
    ⇑(pull mp g x : Lp ℂ ∞ μ) =ᵐ[μ] (fun z => (x : Lp ℂ ∞ μ) (g⁻¹ • z)) :=
  Lp.coeFn_compMeasurePreserving (x : Lp ℂ ∞ μ) (mp g⁻¹)

theorem pull_unit (x : B) : pull mp 1 x = x := by
  apply Lp.ext
  simpa using pull_ae mp 1 x

theorem pull_comp (g h : G) (x : B) : pull mp (g*h) x = pull mp g (pull mp h x) := by
  apply Lp.ext
  refine (pull_ae mp (g*h) x).trans ((pull_ae mp g (pull mp h x)).trans ?_).symm
  simpa [Function.comp_def,mul_smul] using
    (mp g⁻¹).quasiMeasurePreserving.ae_eq_comp (pull_ae mp h x)

theorem pull_mul (g : G) (x y : B) : pull mp g (x*y) = pull mp g x * pull mp g y := by
  apply Lp.ext
  have h := (mp g⁻¹).quasiMeasurePreserving.ae_eq_comp (ess_product x y)
  filter_upwards [pull_ae mp g (x*y),h,pull_ae mp g x,pull_ae mp g y,
    ess_product (pull mp g x) (pull mp g y)] with z a b c d e
  exact a.trans (b.trans ((congrArg₂ (· * ·) c d).symm.trans e.symm))

theorem pull_star (g : G) (x : B) : pull mp g (star x) = star (pull mp g x) := by
  apply Lp.ext
  have h := (mp g⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star (x : Lp ℂ ∞ μ))
  filter_upwards [pull_ae mp g (star x),h,pull_ae mp g x,
    Lp.coeFn_star (pull mp g x : Lp ℂ ∞ μ)] with z a b c d
  exact a.trans (b.trans ((congrArg star c).symm.trans d.symm))

def pullEquiv (g : G) : B ≃⋆ₐ[ℂ] B where
  toFun := pull mp g
  invFun := pull mp g⁻¹
  left_inv x := by rw [← pull_comp,inv_mul_cancel,pull_unit]
  right_inv x := by rw [← pull_comp,mul_inv_cancel,pull_unit]
  map_mul' := pull_mul mp g
  map_add' := map_add _
  map_smul' := map_smul _
  map_star' := pull_star mp g

def inducedAction : G →* (B ≃⋆ₐ[ℂ] B) where
  toFun := pullEquiv mp
  map_one' := by apply DFunLike.ext; intro x; exact pull_unit mp x
  map_mul' := by intro g h; apply DFunLike.ext; intro x; exact pull_comp mp g h x

end
end Entropy
