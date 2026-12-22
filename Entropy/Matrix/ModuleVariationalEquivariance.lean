import Entropy.Matrix.ModuleVariationalCoordinates
import Entropy.Matrix.ModuleVariationalSubspace
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
variable {H F ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [DecidableEq ι]
  (A : VonNeumannAlgebra H) (Ω : H) (N : VonNeumannAlgebra F) (ξ : F)
  (θ : A.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)

theorem module_first_equivariant (j : H →ₗᵢ[ℂ] PiLp 2 (fun _ : ι => F)) (o : ι)
    (hj : j Ω = oneSlot o ξ) (hc : ∀ z i, j z i ∈ vectorOrbit N ξ)
    (ha : ∀ (a : A.toStarSubalgebra) z i, j (a.val z) i = (θ a).val (j z i))
    (U : H ≃ₗᵢ[ℂ] H) (V : F ≃ₗᵢ[ℂ] F)
    (hu : ∀ a : A.toStarSubalgebra, ∃ b : A.toStarSubalgebra,
      U (b.val Ω) = a.val Ω ∧ V ((θ b).val ξ) = (θ a).val ξ)
    (hv : ∀ a : N.toStarSubalgebra, V (a.val ξ) ∈ vectorOrbit N ξ)
    (z : H) : j (U z) o = V (j z o) := by
  have eq (a : A.toStarSubalgebra) (w : H) : ⟪(θ a).val ξ,j w o⟫_ℂ = ⟪a.val Ω,w⟫_ℂ := by
    have he : j (a.val Ω) = oneSlot o ((θ a).val ξ) := by
      ext i
      rw [ha,hj,slot_apply,slot_apply]
      split <;> simp
    rw [← j.inner_map_map (a.val Ω) w,he,finite_slot_pair_left]
  let S := vectorOrbit N ξ
  have hv' : V (j z o) ∈ S := by
    refine closure_minimal (s := range (fun a : N.toStarSubalgebra => a.val ξ))
      (t := V ⁻¹' (S : Set F)) ?_
      ((Submodule.isClosed_topologicalClosure _).preimage V.continuous) (hc z o)
    rintro _ ⟨a,rfl⟩
    exact hv a
  have he (w : F) (hw : w ∈ S) : ⟪w,j (U z) o⟫_ℂ = ⟪w,V (j z o)⟫_ℂ := by
    refine closure_minimal (s := range (fun a : N.toStarSubalgebra => a.val ξ))
      (t := {u | ⟪u,j (U z) o⟫_ℂ = ⟪u,V (j z o)⟫_ℂ}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) hw
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := (show Function.Surjective θ from θ.surjective) a
    obtain ⟨d,hd,hf⟩ := hu b
    change ⟪(θ b).val ξ,j (U z) o⟫_ℂ = ⟪(θ b).val ξ,V (j z o)⟫_ℂ
    rw [eq,← hd,← hf,U.inner_map_map,V.inner_map_map,eq]
  have h := he _ (S.sub_mem (hc (U z) o) hv')
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (by rw [inner_sub_right,h,sub_self]))
end
end Entropy
