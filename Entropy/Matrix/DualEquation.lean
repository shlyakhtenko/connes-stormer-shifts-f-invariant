import Entropy.Matrix.DualPolar

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)

variable (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)


local notation "S" => orbitStandard M ξ hc hs
local notation "C" => tomitaDifference S
local notation "A" => tomitaSum S
local notation "B" => tomitaComplement S

omit [Nontrivial H] in
theorem orbit_projection_values : C ξ = ξ ∧ A ξ = ξ ∧ B ξ = ξ := by
  have hp : realProj (realOrbit M ξ) ξ = ξ :=
    Submodule.starProjection_eq_self_iff.mpr
      (real_orbit_mem M ξ ⟨1,show star (1 : M.toStarSubalgebra) = 1 by simp⟩)
  have hq : realProj (realOrbit M ξ).mulI ξ = 0 := by
    have hh : ξ ∈ (realOrbit M ξ).symplComp := by
      rw [← commutant_orbit_eq M ξ hc]
      exact real_orbit_mem M.commutant ξ
        ⟨1,show star (1 : M.commutant.toStarSubalgebra) = 1 by simp⟩
    change ξ ∈ (realOrbit M ξ).mulI.toSubmoduleᗮ at hh
    rwa [← Submodule.ker_starProjection] at hh
  have hA : A ξ = ξ := by
    change realProj (realOrbit M ξ) ξ + realProj (realOrbit M ξ).mulI ξ = ξ
    rw [hp,hq,add_zero]
  refine ⟨?_,hA,?_⟩
  · change realProj (realOrbit M ξ) ξ - realProj (realOrbit M ξ).mulI ξ = ξ
    rw [hp,hq,sub_zero]
  change ξ + ξ - A ξ = ξ
  rw [hA,add_sub_cancel_right]

theorem dual_equation (b : H →L[ℂ] H) (hb : b ∈ M) (hsa : IsSelfAdjoint b) :
    ∃ y ∈ M.commutant, IsSelfAdjoint y ∧ ‖y‖ ≤ ‖b‖ ∧ y ξ = C (b ξ) ∧
      ∀ v : H, (2 : ℂ) • C (b (C v)) = A (y (B v)) + B (y (A v)) := by
  have hb' : b ∈ M.commutant.commutant := by rwa [commutant_commutant]
  obtain ⟨y,hy,hsy,hn,he⟩ := bounded_equation M.commutant ξ
    (separating_opposite_cyclic M ξ hs) (commutant_separating M ξ hc) 1 (by simp) b hb' hsa
  have hB : tomitaComplement (S).symplComp = A := by
    rw [tomitaComplement,dual_sum,tomitaComplement,sub_sub_cancel]
  simp only [dual_standard M ξ hc hs,dual_difference,dual_sum,hB,star_one,one_smul] at he
  refine ⟨y,hy,hsy,hn,?_,he⟩
  obtain ⟨h₁,h₂,h₃⟩ := orbit_projection_values M ξ hc hs
  have h := he ξ
  rw [h₁,h₂,h₃] at h
  have ht : B (y ξ) = y ξ + y ξ - A (y ξ) := rfl
  rw [ht,add_comm,sub_add_cancel,← two_smul ℂ] at h
  exact (smul_right_injective H (show (2:ℂ) ≠ 0 by norm_num) h).symm

end
end Entropy
