import Entropy.Matrix.StateModel

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  (s : FaithfulNormalState M) (t : FaithfulNormalState N)

theorem state_pair_transport (θ : vnData M ≃⋆ₐ[ℂ] vnData N)
    (hp : ∀ a, t.ρ (θ a) = s.ρ a) (a b : vnData M) :
    (modularPair t.model).form (θ a) (θ b) = (modularPair s.model).form a b := by
  letI := s.nontrivial
  letI := t.nontrivial
  let e := (s.equiv.symm.trans θ).trans t.equiv
  have he (a : vnData M) : e (s.equiv a) = t.equiv (θ a) := by simp [e]
  let ξ := cyclicVector (M := vnData M) s.ρ
  let η := cyclicVector (M := vnData N) t.ρ
  have hφ : ∀ x, vecForm η (e x).val = vecForm ξ x.val := by
    intro x
    obtain ⟨y,rfl⟩ := s.equiv.surjective x
    erw [he y]
    exact (t.vector_eq _).trans ((hp _).trans (s.vector_eq _).symm)
  obtain ⟨U,hξ,hu,hj⟩ := state_polar_implementer ξ η e s.cyclic s.separating
    t.cyclic t.separating hφ
  refine modular_transport s.model t.model θ U.toLinearEquiv.toLinearMap U.inner_map_map ?_ ?_ ?_ a b
  · change U s.model.ξ = t.model.ξ
    rw [s.model_vector,t.model_vector]; exact hξ
  · intro x
    change U (s.model.J x) = t.model.J (U x)
    rw [s.model_J,t.model_J]
    exact hj x
  · intro z x
    change U (s.model.act z x) = t.model.act (θ z) (U x)
    rw [s.model_act,t.model_act,← s.equiv_apply,← t.equiv_apply,hu,he]

end
end Entropy
