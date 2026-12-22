import Entropy.Matrix.SpatialEntropy
import Entropy.Tree.ConditionalLimit

namespace Entropy
open VonNeumannAlgebra FreeGroup
noncomputable section
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (v : H) (hv : ‖v‖ = 1)

include hv in
theorem spatial_site_invariant (W : G → VonNeumannAlgebra H) (hw : ∀ i, matrixFactor (W i))
    (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    (U : H ≃ₗᵢ[ℂ] H) (hu : U v = v) (σ : G ≃ G)
    (h : ∀ i, carriesVN U.conjStarAlgEquiv (W i) (W (σ i)))
    (N : VonNeumannAlgebra H) (hn : N ≤ (sitesJoin W Set.univ).commutant)
    (hk : carriesVN U.conjStarAlgEquiv N N) (A : Finset G) :
    siteConditional v W (A.map σ.toEmbedding) N = siteConditional v W A N := by
  have he : σ '' (A : Set G) = (A.map σ.toEmbedding : Set G) := by
    ext x
    simp
  have hm := (sitesJoin_mono W (Set.subset_univ (A : Set G))).trans (vn_commute_flip hn)
  have ht := spatial_entropy U v hv (finite_sites_factor W hw hc A) hm
    (carries_sites W σ h he) hk
  rw [hu] at ht
  exact ht

include hv in
theorem spatial_center_sum {ι : Type} [DecidableEq ι] [Fintype ι]
    (W : FreeGroup ι → VonNeumannAlgebra H)
    (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    (U : FreeGroup ι → H ≃ₗᵢ[ℂ] H) (hu : ∀ g, U g v = v)
    (h : ∀ g i, carriesVN (U g).conjStarAlgEquiv (W i) (W (g * i))) :
    let Z := sitesJoin W Set.univ
    let C := siteConditional v W
    0 ≤ f (fun A => C A Z.commutant) + f (fun A => C A (vnCenter Z)) := by
  intro Z C
  have hz (g) : carriesVN (U g).conjStarAlgEquiv Z Z :=
    carries_sites W (Equiv.mulLeft g) (h g) (Set.image_univ.trans (Equiv.mulLeft g).surjective.range_eq)
  have hp : vnCenter Z ≤ Z.commutant :=
    (center_pair Z).1.le.trans (vn_commute_mono le_sup_right)
  exact center_conditional_sum v hv W hw hc (center_partition_limit Z)
    (fun g => spatial_site_invariant v hv W hw hc (U g) (hu g) (Equiv.mulLeft g)
      (h g) _ hp (hz g).center)
    (fun g => spatial_site_invariant v hv W hw hc (U g) (hu g) (Equiv.mulLeft g)
      (h g) _ le_rfl (hz g).commutant)

end
end Entropy
