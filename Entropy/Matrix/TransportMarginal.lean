import Entropy.Matrix.CentralMatching
import Entropy.Matrix.Transport

namespace Entropy
open MulOpposite Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M A B : AlgebraData}

variable {D : AlgebraData}
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {m : ModularModel (vnData (normalClosure π)) H}
  {u : Channel A D} {μ : D → ℂ} {l : D →⋆ₐ[ℂ] (H →L[ℂ] H)}
  {σ : B →⋆ₐ[ℂ] (L →L[ℂ] L)} {n : ModularModel (vnData (normalClosure σ)) L}
  {v : Channel B M} {τ : M → ℂ} {r : M →⋆ₐ[ℂ] (L →L[ℂ] L)}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

theorem transport_marginal (h : CentralMarginal π m u μ l)
    (θ : D ≃⋆ₐ[ℂ] M) (ht : ∀ a, τ (θ a) = μ a) :
    CentralMarginal π m (transportChannel θ u) τ
      (l.comp (StarAlgHomClass.toStarAlgHom (R := ℂ) θ.symm)) := by
  refine ⟨h.cyclic,fun a => h.central (θ.symm a),fun a => h.copy (θ.symm a),?_,?_⟩
  · intro a
    exact (h.state _).trans ((ht (θ.symm a)).symm.trans (congrArg τ (θ.apply_symm_apply a)))
  · intro x a
    refine (h.coeff x (θ.symm a)).trans ?_
    rw [← ht,map_mul,θ.apply_symm_apply]
    rfl

theorem conjugacy_coupling (p : VectorPairing M Z)
    (h : CentralMarginal π m u μ l) (k : CentralMarginal σ n v τ r)
    (hp : ∀ a b, p.form a b = τ (a*b)) (θ : D ≃⋆ₐ[ℂ] M) (ht : ∀ a, τ (θ a) = μ a) :
    let U := transportChannel θ u
    let Ω := couplingVector p U v
    let δ := oppositeChart n σ
    ∃ (X : NormalRealization π (couplingLeftHom p U v) m.ξ Ω)
      (Y : NormalRealization δ (couplingRightHom p U v) n.ξ Ω),
      (∀ x y, Commute (X.act x) (Y.act y)) ∧
      (∀ a b, ⟪Ω,X.act (normalInclusion π a) (Y.act (normalInclusion δ (op b)) Ω)⟫_ℂ =
        τ (θ (u a) * v b)) ∧
      ∀ a : D, ∃ (x : (normalClosure π).toStarSubalgebra)
        (y : (normalClosure δ).toStarSubalgebra),
        x.val = l a ∧ y.val = mirror n (star (r (θ a))) ∧ X.act x Ω = Y.act y Ω := by
  intro U Ω δ
  obtain ⟨X,Y,hc,hw,he⟩ := central_matching p (transport_marginal h θ ht) k hp
  refine ⟨X,Y,hc,hw,?_⟩
  intro a
  obtain ⟨x,y,hx,hy,hxy⟩ := he (θ a)
  change x.val = l (θ.symm (θ a)) at hx
  rw [θ.symm_apply_apply] at hx
  exact ⟨x,y,hx,hy,hxy⟩

end
end Entropy
