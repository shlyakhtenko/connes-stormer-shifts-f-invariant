import Entropy.Matrix.TestTransport
import Entropy.Matrix.SpatialTransport

namespace Entropy
open MeasureTheory VonNeumannAlgebra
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

variable [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- Covariance in Lemma 7.3 for the shifts implementing the two centralizer actions. -/
theorem site_rerooting (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (α : G → (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer M ξ).toStarSubalgebra)
    (V : G → K ≃ₗᵢ[ℂ] K) (hv : ∀ g x, carriesVN (V g).conjStarAlgEquiv (W x) (W (g*x)))
    (hθ : ∀ g a, (θ (α g a)).val = (V g).conjStarAlgEquiv (θ a).val)
    (U : G → L ≃ₗᵢ[ℂ] L)
    (hx : ∀ g a v, U g (π (centralElement M ξ a) v) = π (centralElement M ξ (α g a)) (U g v))
    (hy : ∀ g a v, U g (ρ (θ a) v) = ρ (θ (α g a)) (U g v))
    (Q : (RankTwo → G) → G → L →L[ℂ] L)
    (hc : ∀ᵐ i ∂r.law, ∀ n, SiteChart (enlargement f i (n+1))
      (localMirror (testLeft M ξ D η θ W π) (testRight M ξ D η θ W ρ) LocalTest.support) (Q i)) :
    ∀ᵐ i ∂r.law, ∀ s y,
      (U (i s)⁻¹).conjStarAlgEquiv (Q i y) = Q (rerootMap s i) ((i s)⁻¹ * y) := by
  have hs (g : G) (a) (A : Set G) :
      (θ (α g a)).val ∈ sitesJoin W ((Equiv.mulLeft g) '' A) ↔ (θ a).val ∈ sitesJoin W A := by
    rw [hθ]
    exact (carries_sites W (Equiv.mulLeft g) (hv g) (U := A) rfl _).symm
  apply ae_all_iff.mpr
  intro s
  filter_upwards [r.rooted,r.injective,hc,(reroot_preserving r s).quasiMeasurePreserving.ae hc]
    with i hi hj ci cj
  intro y
  let g := (i s)⁻¹
  apply ContinuousLinearMap.ext
  intro v
  have h := reroot_site f i e hf h₀ hi hj s ci cj (U g) (U g).continuous
    (test_transport M ξ D η θ W π ρ (Equiv.mulLeft g) (α g) (hs g) (U g) (hx g) (hy g))
    (g*y) ((U g).symm v)
  rw [(U g).apply_symm_apply,show i s * (g*y) = y from mul_inv_cancel_left _ _] at h
  exact h
end
end Entropy
