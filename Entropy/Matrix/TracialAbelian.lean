import Entropy.Matrix.ClassicalMASA
import Entropy.Matrix.CyclicSupport

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 950000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) (v : H)

theorem separating_opposite_cyclic (hf : ∀ x ∈ N, x v = 0 → x = 0) :
    oppositeCyclic N v := by
  have h := orbit_complement_mem v N.commutant
  rw [commutant_commutant] at h
  have he := hf _ h (by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      Submodule.starProjection_eq_self_iff.mpr (orbit_self v N.commutant),sub_self])
  intro x
  change x ∈ vectorOrbit N.commutant v
  apply Submodule.starProjection_eq_self_iff.mp
  rw [← sub_eq_zero.mp he]
  rfl

theorem tracial_abelian_formula {ι : Type} [DecidableEq ι] [Fintype ι]
    (α : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))
    (hv : ‖v‖ = 1) (hf : ∀ x ∈ N, x v = 0 → x = 0)
    (ht : ∀ x ∈ N, ∀ y ∈ N, ⟪v,x (y v)⟫_ℂ = ⟪v,y (x v)⟫_ℂ)
    (hs : ∀ g (a : N.toStarSubalgebra), vecForm v (α g a).val = vecForm v a.val) :
    let ρ : (vnData N).carrier →⋆ₐ[ℂ] (H →L[ℂ] H) := N.toStarSubalgebra.subtype
    let τ := (vecForm v).comp ρ.toLinearMap
    abelianRates α τ = classicalMASARates ρ α N τ ∧
    abelianInvariant α τ = sSup (classicalMASARates ρ α N τ) := by
  intro ρ τ
  have hc : stateCentralizer N v = N := by
    apply le_antisymm
    · exact fun x hx => ((stateCentralizer_iff N v x).mp hx).1
    exact fun x hx => (stateCentralizer_iff N v x).mpr ⟨hx,ht x hx⟩
  have hr : ∀ a, ρ a ∈ stateCentralizer N v := by rw [hc]; exact fun a => a.property
  have ho : ∀ x ∈ stateCentralizer N v, ∃ a, ρ a = x := by
    rw [hc]
    exact fun x hx => ⟨⟨x,hx⟩,rfl⟩
  have h := abelian_invariant_classical ρ α N v hr (separating_opposite_cyclic N v hf)
    (fun _ _ e => Subtype.ext e) ho hv hs
  rw [hc] at h
  exact h

end
end Entropy
