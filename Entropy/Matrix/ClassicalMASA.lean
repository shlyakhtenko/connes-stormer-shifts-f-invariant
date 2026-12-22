import Entropy.Matrix.ClassicalOrbit
import Entropy.Matrix.OrbitInvariant

namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [DecidableEq ι] [Fintype ι] {M : AlgebraData}
  (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))

def classicalMASARates (B : VonNeumannAlgebra H) (τ : M →ₗ[ℂ] ℂ) : Set EReal :=
  {z | ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (P : OrbitPartition α I),
    invariantOrbitMASA ρ α P B ∧ classicalOrbitValue α P τ z}

theorem abelian_invariant_classical (N : VonNeumannAlgebra H) (v : H)
    (hr : ∀ a, ρ a ∈ stateCentralizer N v)
    (hd : oppositeCyclic N v) (hi : Function.Injective ρ)
    (ho : ∀ x ∈ stateCentralizer N v, ∃ a, ρ a = x)
    (hv : ‖v‖ = 1) (hs : ∀ g a, vecForm v (ρ (α g a)) = vecForm v (ρ a)) :
    let τ := (vecForm v).comp ρ.toLinearMap
    abelianRates α τ = classicalMASARates ρ α (stateCentralizer N v) τ ∧
    abelianInvariant α τ = sSup (classicalMASARates ρ α (stateCentralizer N v) τ) := by
  intro τ
  have h1 : τ 1 = 1 := by
    change vecForm v (ρ 1) = 1
    rw [map_one]
    change ⟪v,v⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K,hv]
  have hp (a : M) : 0 ≤ (τ (star a*a)).re := by
    change 0 ≤ (vecForm v (ρ (star a*a))).re
    rw [map_mul,map_star]
    change 0 ≤ (⟪v,star (ρ a) (ρ a v)⟫_ℂ).re
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    have h := sq_nonneg ‖ρ a v‖
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)] at h
    exact h
  suffices he : abelianRates α τ = classicalMASARates ρ α (stateCentralizer N v) τ from
    ⟨he,congrArg sSup he⟩
  ext z
  constructor
  · rintro ⟨I,fi,di,P,hP,hz⟩
    have hm := (generates_iff_maximal ρ α P N v hr hd hi ho).mp hP
    exact ⟨I,fi,di,P,invariant_of_maximal ρ α P _ hr hi hm,
      (classical_orbit_iff α P τ h1 hp hs z).mpr hz⟩
  rintro ⟨I,fi,di,P,hP,hz⟩
  exact ⟨I,fi,di,P,(generates_iff_maximal ρ α P N v hr hd hi ho).mpr hP.2.2.1,
    (classical_orbit_iff α P τ h1 hp hs z).mp hz⟩

end
end Entropy
