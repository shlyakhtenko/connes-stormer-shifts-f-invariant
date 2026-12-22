import Entropy.Matrix.LocalTests

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {G H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (M : VonNeumannAlgebra H) (ξ : H) (D : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer D η).toStarSubalgebra)
  (W : G → VonNeumannAlgebra K)

variable (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
  (ρ : (stateCentralizer D η).toStarSubalgebra → L →L[ℂ] L)

def shiftTest (e : G ≃ G)
    (α : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer M ξ).toStarSubalgebra)
    (hs : ∀ a (A : Set G), (θ (α a)).val ∈ sitesJoin W (e '' A) ↔ (θ a).val ∈ sitesJoin W A) :
    LocalTest M ξ D η θ W ≃ LocalTest M ξ D η θ W where
  toFun i := ⟨i.support.map e.toEmbedding,α i.elem,by
    rw [Finset.coe_map]
    exact (hs _ _).mpr i.local_mem⟩
  invFun i := ⟨i.support.map e.symm.toEmbedding,α.symm i.elem,by
    rw [Finset.coe_map,← hs,α.apply_symm_apply]
    simpa using i.local_mem⟩
  left_inv i := by
    cases i
    simp [Finset.map_map]
  right_inv i := by
    cases i
    simp [Finset.map_map]

theorem test_transport (e : G ≃ G)
    (α : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer M ξ).toStarSubalgebra)
    (hs : ∀ a (A : Set G), (θ (α a)).val ∈ sitesJoin W (e '' A) ↔ (θ a).val ∈ sitesJoin W A)
    (U : L ≃ₗᵢ[ℂ] L)
    (hx : ∀ a v, U (π (centralElement M ξ a) v) = π (centralElement M ξ (α a)) (U v))
    (hy : ∀ a v, U (ρ (θ a) v) = ρ (θ (α a)) (U v))
    (A : Set G) (v : L) :
    let p := localMirror (testLeft M ξ D η θ W π) (testRight M ξ D η θ W ρ) LocalTest.support
    U (p A v) = p (e '' A) (U v) := by
  exact localMirror_transport _ _ _ e (shiftTest M ξ D η θ W e α hs) U
    (fun i => Finset.coe_map _ _) (fun i => hx i.elem) (fun i => hy i.elem) A v

end
end Entropy
