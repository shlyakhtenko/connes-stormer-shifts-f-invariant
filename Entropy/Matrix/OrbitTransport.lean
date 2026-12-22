import Entropy.Matrix.PolarTransport
import Entropy.Matrix.PolarFixed
import Entropy.Matrix.StateImplementer

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (U : H ≃ₗᵢ[ℂ] K)
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  (ξ : H) (η : K) (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)

theorem real_orbit_map (hξ : U ξ = η)
    (hu : ∀ (a : M.toStarSubalgebra) z, U (a.val z) = (θ a).val (U z))
    {x : H} (hx : x ∈ realOrbit M ξ) : U x ∈ realOrbit N η := by
  refine closure_minimal (s := Set.range (realOrbitMap M ξ))
    (t := U ⁻¹' (realOrbit N η : Set K)) ?_ ((realOrbit N η).isClosed.preimage U.continuous) hx
  rintro _ ⟨a,rfl⟩
  change U (a.val.val ξ) ∈ realOrbit N η
  rw [hu,hξ]
  have hs : IsSelfAdjoint (θ a.val) := by
    rw [isSelfAdjoint_iff,← map_star,a.property.star_eq]
  exact real_orbit_mem N η ⟨θ a.val,hs⟩

theorem state_polar_implementer
    (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
    (hs : ∀ a ∈ M, a ξ = 0 → a = 0)
    (hd : DenseRange (fun b : N.toStarSubalgebra => b.val η))
    (ht : ∀ b ∈ N, b η = 0 → b = 0)
    (hp : ∀ a, vecForm η (θ a).val = vecForm ξ a.val) :
    let J := polarJ (orbitStandard M ξ hc hs)
    let L := polarJ (orbitStandard N η hd ht)
    ∃ W : H ≃ₗᵢ[ℂ] K, W ξ = η ∧
      (∀ (a : M.toStarSubalgebra) z, W (a.val z) = (θ a).val (W z)) ∧
      ∀ x, W (J x) = L (W x) := by
  intro J L
  obtain ⟨W,hξ,hu⟩ := state_implementer ξ η θ hc hd hp
  refine ⟨W,hξ,hu,fun x => (polar_transport W (orbitStandard M ξ hc hs)
    (orbitStandard N η hd ht) ?_ x).symm⟩
  intro y
  refine ⟨real_orbit_map W ξ η θ hξ hu,?_⟩
  intro hy
  have hv : ∀ (b : N.toStarSubalgebra) z, W.symm (b.val z) = (θ.symm b).val (W.symm z) := by
    intro b z
    apply W.injective
    rw [W.apply_symm_apply,hu,θ.apply_symm_apply,W.apply_symm_apply]
  have h := real_orbit_map W.symm η ξ θ.symm (by rw [← hξ,W.symm_apply_apply]) hv (x := W y) hy
  rwa [W.symm_apply_apply] at h

end
end Entropy
