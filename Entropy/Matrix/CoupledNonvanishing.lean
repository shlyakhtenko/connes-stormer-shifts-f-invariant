import Entropy.Matrix.CoupledContractions
import Entropy.Tree.ChartNonvanishing

namespace Entropy
open MeasureTheory Filter VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableMul₂ G] [MeasurableInv G]
  {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] [SecondCountableTopology L]

theorem coupled_nonvanishing (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (M : VonNeumannAlgebra H) (ξ : H) (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L)
    (hφ : ∀ a, ⟪Ω,π a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ)
    (x : M.toStarSubalgebra) {t : ℝ} (ht : 0 < t)
    (hx : stateEigen M ξ t x.val) (hne : x.val ξ ≠ 0)
    (p : Set G → L →L[ℂ] L) (hp : LocalProjection p)
    (U : G → L →L[ℂ] L) (hu : ∀ g v, ‖U g v‖ = ‖v‖)
    (hc : ∀ g A v, U g (p A v) = p ((Equiv.mulLeft g) '' A) (U g v))
    (hs : ∀ g, ∃ u : M.toStarSubalgebra, u.val ∈ unitary (H →L[ℂ] H) ∧
      u.val ∈ stateCentralizer M ξ ∧ U g (π x Ω) = π (u*x*star u) Ω)
    (B : ℕ → VonNeumannAlgebra H) (hb : ∀ n, B n ≤ stateCentralizer M ξ) (hmono : Monotone B)
    (ha : ∀ u ∈ stateCentralizer M ξ, ∀ ε : ℝ, 0 < ε →
      ∃ n, ∃ a ∈ B n, ‖(u-a) ξ‖ < ε)
    (localOp : ℕ → (L →L[ℂ] L) → Prop)
    (hm : ∀ n, ∀ a : M.toStarSubalgebra, a.val ∈ B n → ‖a.val‖ ≤ 1 →
      ∃ b : L →L[ℂ] L, ‖b‖ ≤ 1 ∧ Commute b (π x) ∧ b Ω = π (star a) Ω ∧
        localOp n (π a * b))
    (h : ∀ᵐ i ∂r.law, ∀ n, ∃ Q, SiteChart (enlargement f i (n+1)) p Q ∧
      ∀ y ∈ enlargement f i (n+1), ∀ k ≤ n, y ∉ initialSites f k →
        ∀ z, localOp k z → Commute z (Q y)) :
    ∃ K : Finset G, p (↑K)ᶜ (π x Ω) ≠ 0 := by
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  have hT (g : G) : ∃ T : ℕ → L →L[ℂ] L, (∀ n, ‖T n‖ ≤ 1) ∧
      (∀ n, localOp n (T n)) ∧ Tendsto (fun n => T n (π x Ω)) atTop (nhds (U g (π x Ω))) := by
    obtain ⟨u,h₁,h₂,h₃⟩ := hs g
    rw [h₃]
    exact coupled_conjugation M ξ π Ω hφ x u ht hx h₁ h₂ B hb hmono (ha _ h₂) localOp hm
  choose T hbound hloc hlim using hT
  let a := (‖π x Ω‖ : ℂ)⁻¹
  have hn : ‖a • π x Ω‖ = 1 := by
    have hpos : ‖π x Ω‖ ≠ 0 := by rw [coupled_orbit_norm M ξ π Ω hφ]; exact norm_ne_zero_iff.mpr hne
    simp [a,norm_smul,hpos]
  obtain ⟨K,hK⟩ := chart_nonvanishing r e f hf h₀ _ hn p hp U hu hc T
    (fun g => by simpa only [map_smul] using (hlim g).const_smul a) hbound (by
      filter_upwards [h] with i hi
      intro n
      obtain ⟨Q,hQ,hc'⟩ := hi n
      exact ⟨Q,hQ,fun y hy g k hk hout => hc' y hy k hk hout _ (hloc g k)⟩)
  exact ⟨K,fun hz => hK (by rw [map_smul,hz,smul_zero])⟩

end
end Entropy
