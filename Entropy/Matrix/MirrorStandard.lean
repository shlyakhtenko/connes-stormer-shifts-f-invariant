import Entropy.Matrix.FirstFactor
import Entropy.Matrix.MirrorSwaps

namespace Entropy
open UniformSpace VonNeumannAlgebra
open scoped InnerProductSpace TensorProduct
noncomputable section
set_option maxHeartbeats 1200000
variable {G H I : Type} [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

def actsOnFirst (A N : VonNeumannAlgebra H) (Ω : H) (U : orbitTensor A N Ω ≃ₗᵢ[ℂ] H)
    (T : H →L[ℂ] H) :=
  ∀ u : vectorOrbit A Ω, ∃ w : vectorOrbit A Ω, w.val = T u.val ∧
    ∀ v : vectorOrbit N Ω, T (U ↑(u ⊗ₜ[ℂ] v)) = U ↑(w ⊗ₜ[ℂ] v)

omit [DecidableEq G] in
theorem tensor_excitation (A N : VonNeumannAlgebra H) (Ω : H) (U : orbitTensor A N Ω ≃ₗᵢ[ℂ] H)
    (V : Set G) (p : Set G → H →L[ℂ] H) (F : Finset G) (u : vectorOrbit A Ω)
    (h : ∀ q : N.toStarSubalgebra, hasExcitations V p F (U ↑(u ⊗ₜ[ℂ] orbitVector N Ω q)))
    (v : vectorOrbit N Ω) : hasExcitations V p F (U ↑(u ⊗ₜ[ℂ] v)) := by
  have hc : Continuous (fun w : vectorOrbit N Ω => U ↑(u ⊗ₜ[ℂ] w)) :=
    U.continuous.comp ((Completion.continuous_coe _).comp (continuous_tensor_right u))
  intro B hB hi
  constructor
  · intro hd
    exact (orbitVector_dense N Ω).induction_on v (isClosed_eq ((p B).continuous.comp hc) hc)
      (fun q => (h q B hB hi).1 hd)
  intro x hx hx'
  exact (orbitVector_dense N Ω).induction_on v
    (isClosed_eq ((p B).continuous.comp hc) continuous_const) (fun q => (h q B hB hi).2 x hx hx')

theorem mirror_standard (W : G → VonNeumannAlgebra H) (Ω : H) (V : Set G)
    (N : VonNeumannAlgebra H) (X Y : I → H →L[ℂ] H) (supp : I → Finset G)
    (h : MirrorSwaps W Ω V N X Y supp) (hΩ : ‖Ω‖ = 1) (hV : V.Infinite)
    (hd : DenseRange (fun a : (N ⊔ sitesJoin W V).toStarSubalgebra => a.val Ω)) :
    ∃ U : orbitTensor (sitesJoin W V) N Ω ≃ₗᵢ[ℂ] H,
      (∀ (u : vectorOrbit (sitesJoin W V) Ω) (q : N.toStarSubalgebra),
        U ↑(u ⊗ₜ[ℂ] orbitVector N Ω q) = q.val u.val) ∧
      (∀ T ∈ sitesJoin W V, actsOnFirst (sitesJoin W V) N Ω U T) ∧
      (∀ j, ↑(supp j) ⊆ V → actsOnFirst (sitesJoin W V) N Ω U (X j)) ∧
      ∀ (F : Finset G), ↑F ⊆ V → ∀ (a : (sitesJoin W V).toStarSubalgebra),
        CenteredWord W Ω F a.val → ∀ v : vectorOrbit N Ω,
          hasExcitations V (localMirror X Y supp) F (U ↑(orbitVector (sitesJoin W V) Ω a ⊗ₜ[ℂ] v)) := by
  have hp := localMirror_projection X Y supp
  have hm := mirror_site_motions W Ω V N X Y supp h
  obtain ⟨U,hU⟩ := multiplicity_unitary W Ω V N _ h.sites hp hm hΩ hV h.comm hd
  have ht (T : H →L[ℂ] H) (hc : T ∈ N.commutant)
      (hi : Set.MapsTo T (vectorOrbit (sitesJoin W V) Ω : Set H) (vectorOrbit (sitesJoin W V) Ω : Set H)) :
      actsOnFirst (sitesJoin W V) N Ω U T :=
    fun u => ⟨⟨_,hi u.property⟩,rfl,first_factor_action _ _ _ U hU T hc hi u⟩
  refine ⟨U,hU,fun T hT => ht T (vn_commute_flip h.comm hT) (orbit_invariant Ω hT),?_,?_⟩
  · intro j hj
    apply ht _ (h.extra j hj)
    apply mirror_preserves_orbit _ Ω _ (h.left j hj)
    rw [h.mirror j hj]
    exact Submodule.le_topologicalClosure _ ⟨⟨_,sitesJoin_mono W hj (h.right j)⟩,rfl⟩
  intro F hF a ha v
  apply tensor_excitation _ _ _ U
  intro q
  rw [hU]
  exact centered_excitation W Ω V N _ h.sites hp hm hF ha q.property

end
end Entropy
