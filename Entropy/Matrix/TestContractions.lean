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

theorem test_contractions (Ω : L)
    (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant)
    (hc : ∀ x y, Commute (π x) (ρ y))
    (hm : ∀ x y, ρ (x*y) = ρ y * ρ x) (ht : ∀ x, ρ (star x) = star (ρ x))
    (hn : ∀ x, ‖ρ x‖ ≤ ‖x‖)
    (hv : ∀ a, π (centralElement M ξ a) Ω = ρ (θ a) Ω)
    (hφ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val) (hd : oppositeCyclic D η)
    (f : ℕ → G)
    (ha : ∀ u ∈ stateCentralizer D η, ∀ ε : ℝ, 0 < ε →
      ∃ n, ∃ y ∈ sitesJoin W (initialSites f n), y ∈ stateCentralizer D η ∧ ‖(u-y) η‖ < ε) :
    ∃ B : ℕ → VonNeumannAlgebra H, (∀ n, B n ≤ stateCentralizer M ξ) ∧ Monotone B ∧
      (∀ u ∈ stateCentralizer M ξ, ∀ ε : ℝ, 0 < ε →
        ∃ n, ∃ a ∈ B n, ‖(u-a) ξ‖ < ε) ∧
      ∀ n, ∀ a : M.toStarSubalgebra, a.val ∈ B n → ‖a.val‖ ≤ 1 →
        ∃ b : L →L[ℂ] L, ‖b‖ ≤ 1 ∧ (∀ x, Commute b (π x)) ∧ b Ω = π (star a) Ω ∧
          awayFrom (testLeft M ξ D η θ W π) (testRight M ξ D η θ W ρ) LocalTest.support
            (initialSites f n) (π a * b) := by
  have hmono : Monotone (fun n => sitesJoin W (initialSites f n)) := by
    intro m n h
    exact sitesJoin_mono W (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono h)))
  obtain ⟨B,hb,hm',he,hap⟩ := pullback_exhaustion M ξ D η θ hφ hd _ hmono ha
  refine ⟨B,hb,hm',hap,?_⟩
  intro n a h ha'
  let c : (stateCentralizer M ξ).toStarSubalgebra := ⟨a.val,hb n h⟩
  refine ⟨ρ (θ (star c)),?_,fun x => (hc x _).symm,(hv (star c)).symm,
    test_away M ξ D η θ W π ρ hs hc hm ht c ((he n c).mp h)⟩
  apply (hn _).trans
  apply (NonUnitalStarAlgHom.norm_apply_le θ (star c)).trans
  rw [norm_star]
  exact ha'

end
end Entropy
