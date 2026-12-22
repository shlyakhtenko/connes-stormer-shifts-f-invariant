import Entropy.Matrix.OrbitExtension

namespace Entropy
open WithLp ClosedSubmodule VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 700000
attribute [local instance] vpGroup vpSpace
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (B N : VonNeumannAlgebra H) (h : N ≤ B)
  (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "Ω" => cyclicVector (M := vnData B) ψ

def vnLift (h : N ≤ B) : vnData N →⋆ₐ[ℂ] vnData B :=
  { toFun := fun a => ⟨a.val,h a.property⟩
    map_one' := rfl
    map_zero' := rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl
    map_star' := fun _ => rfl }

def gnsVectorMap : vnData B →ₗ[ℂ] ψ.GNS where
  toFun a := ψ.gnsStarAlgHom a Ω
  map_add' a b := by rw [map_add]; rfl
  map_smul' r a := by rw [map_smul]; rfl

theorem gns_vector_pair (a b : vnData B) :
    ⟪gnsVectorMap B ψ a,gnsVectorMap B ψ b⟫_ℂ = ψ (star a * b) :=
  cyclic_pair (M := vnData B) ψ _ _

theorem restricted_orbit (h : N ≤ B) (e : vnData N →ₗ[ℂ] K)
    (he : ∀ a b, ⟪e a,e b⟫_ℂ = ψ (vnLift B N h (star a * b))) :
    ∃ P : K →L[ℂ] ψ.GNS, (∀ a, P (e a) = gnsVectorMap B ψ (vnLift B N h a)) ∧
      ∀ (a : vnData B) (b : vnData N),
        (∀ x, ψ (star a * vnLift B N h x) = ⟪e b,e x⟫_ℂ) →
        ContinuousLinearMap.adjoint P (gnsVectorMap B ψ a) = e b := by
  let f := (gnsVectorMap B ψ).comp (vnLift B N h).toLinearMap
  have hn (a : vnData N) : ‖f a‖ = ‖e a‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ),he]
    exact congrArg Complex.re (gns_vector_pair B ψ (vnLift B N h a) (vnLift B N h a))
  obtain ⟨P,hp,ht⟩ := orbit_extension e f hn
  refine ⟨P,hp,fun a b hb => ht _ _ (LinearMap.mem_range_self e b) (fun x => ?_)⟩
  exact (gns_vector_pair B ψ a (vnLift B N h x)).trans (hb x)
end
end Entropy
