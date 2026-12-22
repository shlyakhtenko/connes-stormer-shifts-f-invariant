import Entropy.Matrix.TestContractions

namespace Entropy
open MeasureTheory Filter VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableMul₂ G] [MeasurableInv G]
  {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] [SecondCountableTopology L]

variable [DecidableEq G] {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem test_nonvanishing (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (M : VonNeumannAlgebra H) (ξ : H) (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L)
    (hφ : ∀ a, ⟪Ω,π a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ)
    (x : M.toStarSubalgebra) {t : ℝ} (ht : 0 < t)
    (hx : stateEigen M ξ t x.val) (hne : x.val ξ ≠ 0)
    (D : VonNeumannAlgebra K) (η : K)
    (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer D η).toStarSubalgebra)
    (Z : G → VonNeumannAlgebra K)
    (ρ : (stateCentralizer D η).toStarSubalgebra → L →L[ℂ] L)
    (hz : ∀ x y, x ≠ y → Z x ≤ (Z y).commutant)
    (hcomm : ∀ x y, Commute (π x) (ρ y))
    (hm : ∀ x y, ρ (x*y) = ρ y * ρ x) (hstar : ∀ x, ρ (star x) = star (ρ x))
    (hn : ∀ x, ‖ρ x‖ ≤ ‖x‖)
    (hv : ∀ a, π (centralElement M ξ a) Ω = ρ (θ a) Ω)
    (hθ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val) (hcyc : oppositeCyclic D η)
    (ha : ∀ u ∈ stateCentralizer D η, ∀ ε : ℝ, 0 < ε →
      ∃ n, ∃ y ∈ sitesJoin Z (initialSites f n), y ∈ stateCentralizer D η ∧ ‖(u-y) η‖ < ε)
    (W : G → VonNeumannAlgebra L)
    (hΩ : ‖Ω‖ = 1)
    (hd : ∀ᵐ i ∂r.law, ∀ n, ∃ N : VonNeumannAlgebra L,
      MirrorSwaps W Ω (enlargement f i (n+1)) N (testLeft M ξ D η θ Z π) (testRight M ξ D η θ Z ρ) LocalTest.support ∧
      DenseRange (fun a : (N ⊔ sitesJoin W (enlargement f i (n+1))).toStarSubalgebra => a.val Ω))
    (U : G → L →L[ℂ] L) (hu : ∀ g v, ‖U g v‖ = ‖v‖)
    (hc : ∀ g A v, U g (localMirror (testLeft M ξ D η θ Z π) (testRight M ξ D η θ Z ρ) LocalTest.support A v) = localMirror (testLeft M ξ D η θ Z π) (testRight M ξ D η θ Z ρ) LocalTest.support ((Equiv.mulLeft g) '' A) (U g v))
    (hs : ∀ g, ∃ u : M.toStarSubalgebra, u.val ∈ unitary (H →L[ℂ] H) ∧
      u.val ∈ stateCentralizer M ξ ∧ U g (π x Ω) = π (u*x*star u) Ω)
    : ∃ F : Finset G, localMirror (testLeft M ξ D η θ Z π) (testRight M ξ D η θ Z ρ)
        LocalTest.support (↑F)ᶜ (π x Ω) ≠ 0 := by
  obtain ⟨B,hb,hmono,hap,hlocal⟩ := test_contractions M ξ D η θ Z π ρ Ω hz hcomm hm hstar
    hn hv hθ hcyc f ha
  apply mirror_nonvanishing r e f hf h₀ M ξ π Ω hφ x ht hx hne W _ _ _ hΩ hd U hu hc hs
    B hb hmono hap
  intro n a h ha'
  obtain ⟨b,hb',hc',hv',hl⟩ := hlocal n a h ha'
  exact ⟨b,hb',hc' x,hv',hl⟩

end
end Entropy
