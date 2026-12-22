import Entropy.Matrix.FullProjection

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace TensorProduct
noncomputable section
set_option maxHeartbeats 1100000
variable {G H I J : Type} [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (W : G → VonNeumannAlgebra H) (Ω : H) (V : Set G)
  (N : VonNeumannAlgebra H) (L D : J → H →L[ℂ] H) (S : Set G → Set J)

/-- The GNS factor is the closed right orbit with its distinguished cyclic vector.
The last condition describes the state-vector projections on centered elementary tensors. -/
def StandardOnSites : Prop :=
  ∃ U : orbitTensor (sitesJoin W V) N Ω ≃ₗᵢ[ℂ] H,
    (∀ (u : vectorOrbit (sitesJoin W V) Ω) (q : N.toStarSubalgebra),
      U ↑(u ⊗ₜ[ℂ] orbitVector N Ω q) = q.val u.val) ∧
    (∀ T ∈ sitesJoin W V, actsOnFirst (sitesJoin W V) N Ω U T) ∧
    (∀ j ∈ S V, actsOnFirst (sitesJoin W V) N Ω U (L j) ∧
      ∀ a ∈ sitesJoin W V, L j (a Ω) = a (D j Ω)) ∧
    ∀ (F : Finset G), ↑F ⊆ V → ∀ (a : (sitesJoin W V).toStarSubalgebra),
      CenteredWord W Ω F a.val → ∀ v : vectorOrbit N Ω,
        hasExcitations V (fun A => mirrorProjection L D (S A)) F
          (U ↑(orbitVector (sitesJoin W V) Ω a ⊗ₜ[ℂ] v))

theorem standard_on_sites (X Y : I → H →L[ℂ] H) (supp : I → Finset G)
    (h : MirrorSwaps W Ω V N X Y supp) (hΩ : ‖Ω‖ = 1) (hV : V.Infinite)
    (hd : DenseRange (fun a : (N ⊔ sitesJoin W V).toStarSubalgebra => a.val Ω))
    (hl : ∀ j, L j ∈ (sitesJoin W V).commutant)
    (hn : ∀ j, L j ∈ N.commutant)
    (hr : ∀ A, ∀ j ∈ S A, D j ∈ sitesJoin W A)
    (hm : ∀ j, L j Ω = D j Ω)
    (ht : ∀ A, ∀ i, ↑(supp i) ⊆ A → ∃ j ∈ S A, X i = L j ∧ Y i = D j) :
    StandardOnSites W Ω V N L D S := by
  obtain ⟨U,hU,hY,_,he⟩ := mirror_standard W Ω V N X Y supp h hΩ hV hd
  refine ⟨U,hU,hY,?_,?_⟩
  · intro j hj
    have hi := mirror_preserves_orbit _ Ω _ (hl j) (by
      rw [hm]
      exact Submodule.le_topologicalClosure _ ⟨⟨_,hr V j hj⟩,rfl⟩)
    refine ⟨fun u => ⟨⟨_,hi u.property⟩,rfl,first_factor_action _ _ _ U hU _ (hn j) hi u⟩,?_⟩
    intro a ha
    rw [← ContinuousLinearMap.mul_apply,← mem_commutant_iff.mp (hl j) a ha,
      ContinuousLinearMap.mul_apply,hm]
  intro F hF a ha v A hA hi
  have eq := full_mirror_projection W Ω V N X Y supp h hΩ hd L D A hA hi (S A)
    (fun j _ => hl j) (fun j _ => hn j) (hr A) (fun j _ => hm j) (ht A)
  simp only [eq]
  exact he F hF a ha v A hA hi

end
end Entropy
