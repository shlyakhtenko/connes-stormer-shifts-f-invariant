import Entropy.Matrix.ModuleVariationalLaw
import Entropy.Matrix.ModuleVariationalEquivariance
import Entropy.Matrix.ModuleVariationalBound
namespace Entropy
open Matrix VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
variable {H F ι κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {T : AlgebraData} (S : TensorSystem (FreeGroup ι) T)
  (π : T →⋆ₐ[ℂ] (F →L[ℂ] F)) (ξ : F) (Ω : H)
local notation "G" => FreeGroup ι

omit [DecidableEq ι] in
theorem module_transport_law
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (F ≃ₗᵢ[ℂ] F))
    (hv : ∀ g, V g ξ = ξ) (hw : ∀ g a z, π (S.shift g a) (V g z) = V g (π a z))
    (β : G →* (operatorData H ≃⋆ₐ[ℂ] operatorData H))
    (hu : ∀ g a, moduleOperator (β g a) Ω = U g (moduleOperator a Ω))
    (B : VonNeumannAlgebra F) (hb : representationCommutant π = B)
    (j : H →ₗᵢ[ℂ] PiLp 2 (fun _ : κ => F)) (o : κ)
    (hj : j Ω = oneSlot o ξ) (he : ∀ g z, j (U g z) o = V g (j z o)) :
    let L := moduleSpan B j
    letI : CompleteSpace L := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let u := cornerEmbedding L j (module_span_mem B j)
    ∃ ρ : T →⋆ₐ[ℂ] (L →L[ℂ] L), normalClosure ρ = frameAction B (cornerSlot L) ∧
      (∀ g a c, moduleForm ρ u Ω (S.shift g a) (β g c) = moduleForm ρ u Ω a c) ∧
      ∀ a, vecForm (u Ω) (ρ a) = vecForm ξ (π a) := by
  intro L u
  letI : CompleteSpace L := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨ρ,hρ,_,hr⟩ := module_frame_representation B (cornerSlot L) π hb (corner_slot_sum L)
    (corner_slot_commutes L B (module_span_invariant B j))
  have h (a : T) (z : H) : ⟪u Ω,ρ a (u z)⟫_ℂ = ⟪ξ,π a (j z o)⟫_ℂ := by
    have e := hr a o (u z)
    rw [corner_slot_adjoint,corner_slot_adjoint] at e
    change ⟪j Ω,(ρ a (u z)).val⟫_ℂ = _
    rw [hj,finite_slot_pair_left,e]
    rfl
  refine ⟨ρ,hρ,?_,?_⟩
  · intro g a c
    change ⟪u Ω,ρ (S.shift g a) (u (moduleOperator (β g c) Ω))⟫_ℂ =
      ⟪u Ω,ρ a (u (moduleOperator c Ω))⟫_ℂ
    rw [h,h,hu,he,hw]
    exact (congrArg (fun v => ⟪v,V g (π a (j (moduleOperator c Ω) o))⟫_ℂ)
      (hv g).symm).trans ((V g).inner_map_map _ _)
  intro a
  change ⟪u Ω,ρ a (u Ω)⟫_ℂ = _
  rw [h,hj,slot_apply,if_pos rfl]
  rfl
end
end Entropy
