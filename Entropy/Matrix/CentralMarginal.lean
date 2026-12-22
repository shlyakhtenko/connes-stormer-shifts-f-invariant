import Entropy.Matrix.FullMirror
import Entropy.Matrix.PinchCoefficient
import Entropy.Matrix.CentralCopy

namespace Entropy
open MulOpposite Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M A B : AlgebraData}

structure CentralMarginal (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (m : ModularModel (vnData (normalClosure π)) H)
    (u : Channel A M) (τ : M → ℂ) (l : M →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop where
  cyclic : DenseRange (fun x => π x m.ξ)
  central : ∀ a, l a ∈ stateCentralizer (normalClosure π) m.ξ
  copy : ∀ a, mirror m (star (l a)) m.ξ = l a m.ξ
  state : ∀ a, ⟪m.ξ,l a m.ξ⟫_ℂ = τ a
  coeff : ∀ x a, ⟪m.ξ,π x (l a m.ξ)⟫_ℂ = τ (u x * a)

variable {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {m : ModularModel (vnData (normalClosure π)) H}
  {u : Channel A M} {τ : M → ℂ} {l : M →⋆ₐ[ℂ] (H →L[ℂ] H)}

theorem central_inner (h : CentralMarginal π m u τ l) (a b : M) :
    ⟪l a m.ξ,l b m.ξ⟫_ℂ = τ (star a * b) := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,← ContinuousLinearMap.mul_apply,← map_mul,h.state]

theorem central_right_inner (h : CentralMarginal π m u τ l) (a : M) (x : A) :
    ⟪l a m.ξ,oppositeChart m π (op x) m.ξ⟫_ℂ = τ (star a * u x) := by
  rw [← h.copy a,opposite_chart_apply,mirror_apply,mirror_apply,m.fixed,m.anti,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,← map_star,
    h.coeff,← h.state,← h.state,map_mul,map_mul,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]
  exact ((stateCentralizer_iff _ _ _).mp (h.central _)).2 _
    ((stateCentralizer_iff _ _ _).mp (h.central _)).1

theorem central_marginal_of_pinch
    {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
    (q : I → ℝ) (hq : ∀ i, 0 < q i)
    (j : ∀ U : Finset G, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] A)
    (hs : ∀ (a : (normalClosure π).toStarSubalgebra) x, m.act a x = a.val x)
    (he : ∀ U X, m.J (π (j U X) m.ξ) = π (j U (weightedStar (blockWeight q) X)) m.ξ)
    (P : Channel A A) (hd : Dense (⋃ U, Set.range (j U)))
    (hP : ∀ U i k, P (j U (single i k 1)) =
      if blockWeight q i ^ 2 = blockWeight q k ^ 2 then j U (single i k 1) else 0)
    (hc : DenseRange (fun x => π x m.ξ))
    (ha : ∀ a, l a ∈ stateCentralizer (normalClosure π) m.ξ)
    (ht : ∀ a, ⟪m.ξ,l a m.ξ⟫_ℂ = τ a) (hu : ∀ x, l (u x) = π (P x)) :
    CentralMarginal π m u τ l := by
  refine ⟨hc,ha,fun a => central_copy π q hq j m hs he hd hc _ (ha a),ht,?_⟩
  intro x a
  rw [← ht,map_mul,hu,ContinuousLinearMap.mul_apply]
  exact (pinch_coefficient π q (fun i => (hq i).ne') j m hs he P hd hP _ (ha a) x).symm

end
end Entropy
