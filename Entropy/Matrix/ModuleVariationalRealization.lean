import Entropy.Matrix.ModuleVariationalExpectation
import Entropy.Matrix.ModuleVariationalCoordinates
namespace Entropy
open VonNeumannAlgebra Set WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
variable {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem module_centralizer_lift (A : VonNeumannAlgebra H) (Ω : H)
    (B : VonNeumannAlgebra F) (ξ : F) (h : eigenSpanState B ξ)
    (θ : A.toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer B.commutant ξ).toStarSubalgebra)
    (hθ : ∀ a, vecForm ξ (θ a).val = vecForm Ω a.val)
    {G : Type} [Group G] {C : VonNeumannAlgebra H}
    {T : (H →L[ℂ] H) →ₗ[ℝ] ℝ} {t : ℝ} {U : G →* (H ≃ₗᵢ[ℂ] H)}
    (m : ModuleLabelTrace A.commutant C T (vectorOrbit A Ω).starProjection t U)
    (hf : ∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    {I : J → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (P : ∀ k, LabelPartition (I k) (operatorData H))
    (hp : sSup (range (fun k => partitionAlgebra (P k))) = C)
    (hm : Monotone (fun k => partitionAlgebra (P k))) :
    ∃ n : ℕ, ∃ j : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin (n+1) => F),
    j Ω = oneSlot 0 ξ ∧ (∀ z, oneSlot 0 z ∈ moduleSpan B j) ∧
    (∀ z i, j z i ∈ vectorOrbit (stateCentralizer B.commutant ξ) ξ) ∧
    (∀ (a : A.toStarSubalgebra) z i, j (a.val z) i = (θ a).val (j z i)) ∧
    let S := moduleSpan B j
    letI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let M := frameAction B (cornerSlot S)
    let u := cornerEmbedding S j (module_span_mem B j)
    (∀ x ∈ A, ∃ y ∈ M, (∀ a, y (u a) = u (x a)) ∧ (∀ a, star y (u a) = u (star x a))) ∧
    (∀ y ∈ M, ∃ x ∈ A, ∀ a b, ⟪u a,y (u b)⟫_ℂ = ⟪a,x b⟫_ℂ) ∧
    ∃ Q : ∀ k, LabelPartition (I k) (operatorData S),
      (∀ k r a, projectionAtom (Q k) r (u a) = u (projectionAtom (P k) r a)) ∧
      Monotone (fun k => partitionAlgebra (Q k)) ∧
      let D := sSup (range (fun k => partitionAlgebra (Q k)))
      D = (D ⊔ M).commutant := by
  obtain ⟨n,j,hj,hc,ha⟩ := module_coordinate_embedding A Ω _ ξ θ hθ m hf
  have ho (z : F) : oneSlot 0 z ∈ moduleSpan B j := by
    refine (eigen_cyclic B.commutant ξ (module_eigen_dual B ξ h).1.2).induction_on
      (p := fun w => oneSlot 0 w ∈ moduleSpan B j) z
      ((Submodule.isClosed_topologicalClosure _).preimage (oneSlot (0 : Fin (n+1))).continuous) ?_
    intro a
    rw [slot_amplify,← hj]
    exact module_span_invariant B j _ a.property _ (module_span_mem B j Ω)
  refine ⟨n,j,hj,ho,hc,ha,module_corner_lift A B ξ j (module_eigen_test B ξ h)
    ?_ ?_ ?_ 0 ho P C hp hm m.sub m.abelian m.maximal⟩
  · rw [module_eigen_orbit B ξ h]
    exact hc
  · intro x hx
    obtain ⟨y,hy,he⟩ := module_eigen_expectation B ξ h x hx
    obtain ⟨a,ea⟩ := θ.surjective ⟨y,hy⟩
    change θ a = ⟨y,hy⟩ at ea
    refine ⟨a.val,a.property,?_⟩
    intro z i w hw
    rw [ha,ea]
    exact he _ (by rw [module_eigen_orbit B ξ h]; exact hc z i) w hw
  intro a h₁
  let b : A.toStarSubalgebra := ⟨a,h₁⟩
  refine ⟨(θ b).val,((stateCentralizer_iff _ _ _).mp (θ b).property).1,?_,?_⟩
  · intro z
    ext i
    exact (ha b z i).symm
  intro z
  ext i
  have e := ha (star b) z i
  rw [map_star] at e
  exact e.symm
end
end Entropy
