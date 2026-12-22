import Entropy.Matrix.TracialAbelian

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) (v : H)
  {ι I : Type} [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I]

abbrev traceOn (V : VonNeumannAlgebra H) : (vnData V).carrier →ₗ[ℂ] ℂ :=
  (vecForm v).comp V.toStarSubalgebra.subtype.toLinearMap

theorem classical_attainment (hv : ‖v‖ = 1) (hd : oppositeCyclic N v)
    (α : FreeGroup ι →* (vnData (stateCentralizer N v) ≃⋆ₐ[ℂ] vnData (stateCentralizer N v)))
    (hs : ∀ g a, traceOn v (stateCentralizer N v) (α g a) = traceOn v (stateCentralizer N v) a)
    (P : OrbitPartition α I) (z : EReal)
    (hg : generatesMASA α (traceOn v (stateCentralizer N v)) P)
    (hp : orbitRate α (traceOn v (stateCentralizer N v)) P = z)
    (hz : abelianInvariant α (traceOn v (stateCentralizer N v)) = z) :
    let V := stateCentralizer N v
    let ρ : (vnData V).carrier →⋆ₐ[ℂ] (H →L[ℂ] H) := V.toStarSubalgebra.subtype
    invariantOrbitMASA ρ α P V ∧ classicalOrbitValue α P (traceOn v V) z ∧
      sSup (classicalMASARates ρ α V (traceOn v V)) = z := by
  intro V ρ
  have hr : ∀ a, ρ a ∈ V := fun a => a.property
  have hi : Function.Injective ρ := fun _ _ e => Subtype.ext e
  have ho : ∀ x ∈ V, ∃ a, ρ a = x := fun x hx => ⟨⟨x,hx⟩,rfl⟩
  have ht := abelian_invariant_classical ρ α N v hr hd hi ho hv hs
  have hm := (generates_iff_maximal ρ α P N v hr hd hi ho).mp hg
  refine ⟨invariant_of_maximal ρ α P V hr hi hm,?_,ht.2.symm.trans hz⟩
  apply (classical_orbit_iff α P _ _ _ hs z).mpr hp
  · change vecForm v (ρ 1) = 1
    rw [map_one]
    change ⟪v,v⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K,hv]
  intro a
  change 0 ≤ (vecForm v (ρ (star a*a))).re
  rw [map_mul,map_star]
  change 0 ≤ (⟪v,star (ρ a) (ρ a v)⟫_ℂ).re
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have h := sq_nonneg ‖ρ a v‖
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  exact h

end
end Entropy
