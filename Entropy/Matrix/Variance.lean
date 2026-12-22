import Entropy.Channel.Generating
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Entropy
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {M : AlgebraData} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def linearPredual (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) : StrongDual ℂ X ≃ₗᵢ[ℂ] M :=
  e.trans (starₗᵢ ℂ)

theorem linearPredual_eval (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) (a : M) (w : X) :
    (linearPredual e).symm a w = e.symm (star a) w := rfl

theorem predual_scalar (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (a : M) (w : X) (z : ℂ) :
    e.symm (z • a) w = z * e.symm a w := by rw [map_smul]; rfl

theorem scalar_coefficients :
    ∃ e : StrongDual ℂ ℂ ≃ₗᵢ[ℂ] ℂ, ∀ x y : ℂ, ∃ w : ℂ, ∀ a : ℂ, ⟪x,a * y⟫_ℂ = e.symm a w := by
  refine ⟨(ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).symm,fun x y => ⟨y * conj x,?_⟩⟩
  intro a
  change a * y * conj x = (y * conj x) * a
  ring

end
end Entropy
