import Entropy.Matrix.Multiplicity

namespace Entropy
open UniformSpace VonNeumannAlgebra
open scoped InnerProductSpace TensorProduct
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A N : VonNeumannAlgebra H) (Ω : H)

theorem mirror_preserves_orbit (T : H →L[ℂ] H) (ht : T ∈ A.commutant)
    (hv : T Ω ∈ vectorOrbit A Ω) :
    Set.MapsTo T (vectorOrbit A Ω : Set H) (vectorOrbit A Ω : Set H) := by
  intro v hv'
  refine closure_minimal ?_ ((Submodule.isClosed_topologicalClosure _).preimage T.continuous) hv'
  rintro _ ⟨a,rfl⟩
  change T (a.val Ω) ∈ vectorOrbit A Ω
  rw [← ContinuousLinearMap.mul_apply,← mem_commutant_iff.mp ht a.val a.property,
    ContinuousLinearMap.mul_apply]
  exact orbit_invariant Ω a.property hv

theorem first_factor_action (U : orbitTensor A N Ω ≃ₗᵢ[ℂ] H)
    (hU : ∀ (u : vectorOrbit A Ω) (q : N.toStarSubalgebra),
        U ↑(u ⊗ₜ[ℂ] orbitVector N Ω q) = q.val u.val)
    (T : H →L[ℂ] H) (ht : T ∈ N.commutant)
    (hi : Set.MapsTo T (vectorOrbit A Ω : Set H) (vectorOrbit A Ω : Set H))
    (u : vectorOrbit A Ω) (v : vectorOrbit N Ω) :
    T (U ↑(u ⊗ₜ[ℂ] v)) = U ↑((⟨T u.val,hi u.property⟩ : vectorOrbit A Ω) ⊗ₜ[ℂ] v) := by
  refine (orbitVector_dense N Ω).induction_on v ?_ ?_
  · apply isClosed_eq
    · exact T.continuous.comp (U.continuous.comp ((Completion.continuous_coe _).comp
        (continuous_tensor_right u)))
    exact U.continuous.comp ((Completion.continuous_coe _).comp (continuous_tensor_right _))
  intro q
  rw [hU,hU]
  exact DFunLike.congr_fun (mem_commutant_iff.mp ht q.val q.property).symm u.val

end
end Entropy
