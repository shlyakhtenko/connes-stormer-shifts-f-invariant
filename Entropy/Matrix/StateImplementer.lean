import Entropy.Matrix.GramUnitary
import Entropy.Matrix.SpatialNormal

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  (ξ : H) (η : K) (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)

theorem state_implementer
    (hx : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
    (hy : DenseRange (fun b : N.toStarSubalgebra => b.val η))
    (hs : ∀ a, vecForm η (θ a).val = vecForm ξ a.val) :
    ∃ U : H ≃ₗᵢ[ℂ] K, U ξ = η ∧ ∀ (a : M.toStarSubalgebra) z, U (a.val z) = (θ a).val (U z) := by
  let x := fun a : M.toStarSubalgebra => a.val ξ
  let y := fun a : M.toStarSubalgebra => (θ a).val η
  have hdy : DenseRange y := by
    refine Dense.mono (s₁ := Set.range (fun b : N.toStarSubalgebra => b.val η)) ?_ hy
    rintro _ ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := θ.surjective b
    exact ⟨a,rfl⟩
  have he (a b : M.toStarSubalgebra) : ⟪x a,x b⟫_ℂ = ⟪y a,y b⟫_ℂ := by
    have h := hs (star a * b)
    rw [map_mul,map_star] at h
    change ⟪a.val ξ,b.val ξ⟫_ℂ = ⟪(θ a).val η,(θ b).val η⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right (θ a).val]
    exact h.symm
  obtain ⟨U,hU⟩ := gram_unitary x y (Dense.mono (s₁ := Set.range x) Submodule.subset_span hx)
    (Dense.mono (s₁ := Set.range y) Submodule.subset_span hdy) he
  refine ⟨U,?_,?_⟩
  · have h := hU 1
    dsimp only [x,y] at h
    rw [map_one] at h
    exact h
  intro a z
  refine hx.induction_on (p := fun v => U (a.val v) = (θ a).val (U v)) z
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  change U (x (a*b)) = (θ a).val (U (x b))
  rw [hU,hU]
  dsimp only [y]
  rw [map_mul]
  rfl

attribute [local instance] vpGroup vpSpace

theorem implementer_normal (U : H ≃ₗᵢ[ℂ] K)
    (hu : ∀ (a : M.toStarSubalgebra) z, U (a.val z) = (θ a).val (U z))
    (x : vectorSpacePredual N) :
    ∃ y : vectorSpacePredual M, ∀ a, (concretePredual N).symm (θ a) x =
        (concretePredual M).symm a y := by
  let f : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra :=
    ⟨θ.toAlgEquiv.toLinearEquiv.toLinearMap,show Continuous θ from (StarAlgEquiv.isometry θ).continuous⟩
  let L : StrongDual ℂ N.toStarSubalgebra →L[ℂ] StrongDual ℂ M.toStarSubalgebra :=
    f.precomp ℂ
  have h : vectorSpacePredual N ≤ (vectorSpacePredual M).comap L.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨u,v⟩,rfl⟩
      obtain ⟨p,rfl⟩ := U.surjective u
      obtain ⟨q,rfl⟩ := U.surjective v
      suffices e : L (preVector N (U p) (U q)).val = (preVector M p q).val by
        change L (preVector N (U p) (U q)).val ∈ vectorSpacePredual M
        rw [e]
        exact (preVector M p q).property
      apply ContinuousLinearMap.ext
      intro a
      change ⟪U p,(θ a).val (U q)⟫_ℂ = ⟪p,a.val q⟫_ℂ
      rw [← hu,U.inner_map_map]
    · exact (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  exact ⟨⟨L x.val,h x.property⟩,fun _ => rfl⟩

end
end Entropy
