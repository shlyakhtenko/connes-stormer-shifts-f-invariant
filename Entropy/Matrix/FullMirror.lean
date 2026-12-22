import Entropy.Matrix.OppositeChart

namespace Entropy
open MulOpposite
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M A B : AlgebraData}

theorem realization_vectors {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    {ξ : H} {Ω : K} (X : NormalRealization π ρ ξ Ω) (hd : DenseRange (fun a => π a ξ)) :
    ∃ V : H →ₗᵢ[ℂ] K, (∀ a : (normalClosure π).toStarSubalgebra, V (a.val ξ) = X.act a Ω) ∧ ∀ x, V (π x ξ) = ρ x Ω := by
  let j : (vnData (normalClosure π)).carrier →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    (normalClosure π).toStarSubalgebra.subtype
  have hd' : DenseRange (fun a => j a ξ) := by
    intro z
    apply closure_mono _ (hd z)
    rintro _ ⟨a,rfl⟩
    exact ⟨normalInclusion π a,rfl⟩
  obtain ⟨V,hn,hv,hi⟩ := marginal_isometry (A := vnData (normalClosure π)) j X.act ξ Ω hd' X.state
  have he (a : (normalClosure π).toStarSubalgebra) : V (a.val ξ) = X.act a Ω :=
    (hi a ξ).trans (congrArg (X.act a) hv)
  exact ⟨⟨V.toLinearMap,hn⟩,he,fun x => (he (normalInclusion π x)).trans
    (DFunLike.congr_fun (X.local_eq x) Ω)⟩

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace L] in
theorem matching_vectors {D E : Type} (x : D → H) (y : E → L)
    (hx : DenseRange x) (hy : DenseRange y) (V : H →ₗᵢ[ℂ] K) (W : L →ₗᵢ[ℂ] K)
    (z : E → H) (a : H) (b : L) (hn : ‖a‖ = ‖b‖)
    (hc : ∀ i j, ⟪V (x i),W (y j)⟫_ℂ = ⟪x i,z j⟫_ℂ)
    (hb : ∀ j, ⟪a,z j⟫_ℂ = ⟪b,y j⟫_ℂ) : V a = W b := by
  have he (j : E) : ⟪V a,W (y j)⟫_ℂ = ⟪a,z j⟫_ℂ := by
    refine hx.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) a
    rintro _ ⟨i,rfl⟩
    exact hc i j
  have h : ⟪V a,W b⟫_ℂ = ⟪b,b⟫_ℂ := by
    refine hy.induction_on (p := fun t => ⟪V a,W t⟫_ℂ = ⟪b,t⟫_ℂ) b (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro j
    exact (he j).trans (hb j)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have h' := inner_conj_symm (𝕜 := ℂ) (W b) (V a)
  rw [h] at h'
  rw [inner_sub_left,inner_sub_right,inner_sub_right,← h',h,V.inner_map_map,W.inner_map_map,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hn]
  simp

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  (p : VectorPairing M Z) (u : Channel A M) (v : Channel B M)

theorem full_mirror
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : (oppositeData B).carrier →⋆ₐ[ℂ] (L →L[ℂ] L)}
    {ξ : H} {η : L} (hξ : DenseRange (fun x => π x ξ)) (hη : DenseRange (fun y => σ y η))
    (X : NormalRealization π (couplingLeftHom p u v) ξ (couplingVector p u v))
    (Y : NormalRealization σ (couplingRightHom p u v) η (couplingVector p u v))
    (z : B → H) (a : (normalClosure π).toStarSubalgebra)
    (b : (normalClosure σ).toStarSubalgebra) (hn : ‖a.val ξ‖ = ‖b.val η‖)
    (hc : ∀ x y, p.form (u (star x)) (v y) = ⟪π x ξ,z y⟫_ℂ)
    (hb : ∀ y, ⟪a.val ξ,z y⟫_ℂ = ⟪b.val η,σ (op y) η⟫_ℂ) :
    X.act a (couplingVector p u v) = Y.act b (couplingVector p u v) := by
  obtain ⟨V,hV,hx⟩ := realization_vectors X hξ
  obtain ⟨W,hW,hy⟩ := realization_vectors Y hη
  rw [← hV,← hW]
  refine matching_vectors _ _ hξ hη V W (fun y => z (unop y)) _ _ hn ?_ (fun y => hb (unop y))
  intro x y
  rw [hx,hy,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,← map_star]
  exact (coupling_coefficient p u v (star x) (unop y)).trans (hc x (unop y))

end
end Entropy
