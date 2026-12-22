import Entropy.Matrix.CentralMarginal

namespace Entropy
open MulOpposite Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M A B : AlgebraData}

variable {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {m : ModularModel (vnData (normalClosure π)) H}
  {u : Channel A M} {τ : M → ℂ} {l : M →⋆ₐ[ℂ] (H →L[ℂ] H)}
  {σ : B →⋆ₐ[ℂ] (L →L[ℂ] L)} {n : ModularModel (vnData (normalClosure σ)) L}
  {v : Channel B M} {r : M →⋆ₐ[ℂ] (L →L[ℂ] L)}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  (p : VectorPairing M Z)

theorem central_matching (h : CentralMarginal π m u τ l) (k : CentralMarginal σ n v τ r)
    (hp : ∀ a b, p.form a b = τ (a*b)) :
    let Ω := couplingVector p u v
    let δ := oppositeChart n σ
    ∃ (X : NormalRealization π (couplingLeftHom p u v) m.ξ Ω)
      (Y : NormalRealization δ (couplingRightHom p u v) n.ξ Ω),
      (∀ x y, Commute (X.act x) (Y.act y)) ∧
      (∀ a b, ⟪Ω,X.act (normalInclusion π a) (Y.act (normalInclusion δ (op b)) Ω)⟫_ℂ =
        τ (u a * v b)) ∧
      ∀ a : M, ∃ (x : (normalClosure π).toStarSubalgebra)
        (y : (normalClosure δ).toStarSubalgebra),
        x.val = l a ∧ y.val = mirror n (star (r a)) ∧ X.act x Ω = Y.act y Ω := by
  intro Ω δ
  have h₁ (a : A) : p.form (u a) 1 = ⟪m.ξ,π a m.ξ⟫_ℂ := by
    rw [hp]
    simpa only [map_one,ContinuousLinearMap.one_apply] using (h.coeff a 1).symm
  have h₂ (b : B) : p.form 1 (v b) = ⟪n.ξ,δ (op b) n.ξ⟫_ℂ := by
    unfold δ
    rw [hp,one_mul,opposite_chart_state]
    simpa only [map_one,ContinuousLinearMap.one_apply,mul_one] using (k.coeff b 1).symm
  have hd := opposite_chart_cyclic n σ k.cyclic
  obtain ⟨X,Y,hc,hw⟩ := joint_normal_extension p u v π δ m.ξ n.ξ h.cyclic hd h₁ h₂
  refine ⟨X,Y,hc,fun a b => (hw a b).trans (hp _ _),?_⟩
  intro a
  let x : (normalClosure π).toStarSubalgebra := ⟨l a,((stateCentralizer_iff _ _ _).mp (h.central a)).1⟩
  let y : (normalClosure δ).toStarSubalgebra := ⟨mirror n (star (r a)),
    (opposite_chart_closure n σ _).mpr ((normalClosure σ).toStarSubalgebra.star_mem'
      ((stateCentralizer_iff _ _ _).mp (k.central a)).1)⟩
  have hy : y.val n.ξ = r a n.ξ := k.copy a
  refine ⟨x,y,rfl,rfl,full_mirror p u v h.cyclic hd X Y (fun b => l (v b) m.ξ) x y ?_ ?_ ?_⟩
  · rw [hy]
    change ‖l a m.ξ‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ),central_inner h,central_inner k]
  · intro c b
    rw [hp,← h.coeff,map_star,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  · intro b
    rw [hy]
    exact (central_inner h a (v b)).trans (central_right_inner k a b).symm

end
end Entropy
