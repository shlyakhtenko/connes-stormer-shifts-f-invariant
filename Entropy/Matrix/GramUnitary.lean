import Entropy.Matrix.LiftStar

namespace Entropy
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
theorem dense_isometry_onto {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : E →ₗᵢ[ℂ] H) {I : Type} (x : I → H)
    (hx : Dense (Submodule.span ℂ (Set.range x) : Set H))
    (h : ∀ i, ∃ u, f u = x i) : Function.Surjective f := by
  have e : Submodule.span ℂ (Set.range x) ≤ LinearMap.range f.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  intro y
  exact closure_minimal (show (Submodule.span ℂ (Set.range x) : Set H) ⊆ Set.range f from e)
    f.isometry.isClosedEmbedding.isClosed_range (hx y)

theorem gram_unitary {I : Type} (x : I → H) (y : I → K)
    (hx : Dense (Submodule.span ℂ (Set.range x) : Set H))
    (hy : Dense (Submodule.span ℂ (Set.range y) : Set K))
    (he : ∀ i j, ⟪x i,x j⟫_ℂ = ⟪y i,y j⟫_ℂ) :
    ∃ W : H ≃ₗᵢ[ℂ] K, ∀ i, W (x i) = y i := by
  let S := Submodule.span ℂ (Set.range fun i => (x i,y i))
  have h (p : H × K) (hp : p ∈ S) (q : H × K) (hq : q ∈ S) :
      ⟪p.1,q.1⟫_ℂ = ⟪p.2,q.2⟫_ℂ := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨i,rfl⟩ := hp
      induction hq using Submodule.span_induction with
      | mem q hq => obtain ⟨j,rfl⟩ := hq; exact he i j
      | zero => simp
      | add a b _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,ha,hb]
      | smul c a _ ha => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,ha]
    | zero => simp
    | add a b _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,ha,hb]
    | smul c a _ ha => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,ha]
  let P := S.topologicalClosure
  have hn : ∀ p : P, ‖p.val.1‖ = ‖p.val.2‖ := by
    have e : (S : Set (H × K)) ⊆ {p | ‖p.1‖ = ‖p.2‖} := by
      intro p hp
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),h p hp p hp]
    exact fun p => closure_minimal e (isClosed_eq (by fun_prop) (by fun_prop)) p.property
  letI : CompleteSpace P := S.isClosed_topologicalClosure.completeSpace_coe
  let f : P →ₗᵢ[ℂ] H :=
    ⟨(LinearMap.fst ℂ H K).comp P.subtype,fun p => by
      change ‖p.val.1‖ = ‖p.val‖
      rw [Prod.norm_def,hn,max_self]⟩
  let g : P →ₗᵢ[ℂ] K :=
    ⟨(LinearMap.snd ℂ H K).comp P.subtype,fun p => by
      change ‖p.val.2‖ = ‖p.val‖
      rw [Prod.norm_def,hn,max_self]⟩
  let u : I → P := fun i => ⟨(x i,y i),S.le_topologicalClosure
    (Submodule.subset_span (Set.mem_range_self i))⟩
  let A := LinearIsometryEquiv.ofSurjective f (dense_isometry_onto f x hx (fun i => ⟨u i,rfl⟩))
  let B := LinearIsometryEquiv.ofSurjective g (dense_isometry_onto g y hy (fun i => ⟨u i,rfl⟩))
  refine ⟨A.symm.trans B,fun i => ?_⟩
  change B (A.symm (A (u i))) = _
  rw [A.symm_apply_apply]
  rfl

end
end Entropy
