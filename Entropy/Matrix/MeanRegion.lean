import Entropy.Matrix.RegionCovariance
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [Group G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableMul₂ G] [MeasurableInv G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  (v : H) (hv : ‖v‖ = 1) (X Y : G → VonNeumannAlgebra H)
  (U : G → H ≃ₗᵢ[ℂ] H) (hu : ∀ g, U g v = v)
  (hx : ∀ g i, carriesVN (U g).conjStarAlgEquiv (X i) (X (g * i)))
  (hy : ∀ g i, carriesVN (U g).conjStarAlgEquiv (Y i) (Y (g * i)))
  (f : ℕ → G) (n : ℕ)
  (r : GaboriauLyonsInput G)
    (mx : ∀ i, matrixFactor (X i)) (my : ∀ i, matrixFactor (Y i))
    (cx : ∀ i k, i ≠ k → X i ≤ (X k).commutant)
    (cy : ∀ i k, i ≠ k → Y i ≤ (Y k).commutant)
    (cc : ∀ i k, X i ≤ (Y k).commutant)

include hu hv hx hy mx my cx cy cc in
theorem mean_region_invariance (s : RankTwo) (A : Finset RankTwo) :
    let h := fun N B => ∫ i, regionValue v X Y f n N B i ∂r.law
    h (regionP X Y f n) (leftSet s A) = h (regionP X Y f n) A ∧
    h (regionQ X Y f n) (leftSet s A) = h (regionQ X Y f n) A := by
  intro h
  have test := enlargement_entropy v hv X Y mx my cx cy cc f n A
  have aux (N : (RankTwo → G) → VonNeumannAlgebra H)
      (hn : ∀ i, N i ≤ (sitesJoin X (enlargement f i n) ⊔ sitesJoin Y (enlargement f i n)).commutant)
      (hc : ∀ i t, carriesVN (U (i t)⁻¹).conjStarAlgEquiv (N i) (N (rerootMap t i)))
      (hm : Measurable (regionValue v X Y f n N A)) :
      h N (leftSet s A) = h N A := by
    have he := integral_map (reroot_measurable (G := G) s).aemeasurable
      (hm.aestronglyMeasurable (μ := r.law.map (rerootMap s)))
    rw [r.invariant s] at he
    refine Eq.trans ?_ he.symm
    exact integral_congr_ae (Filter.Eventually.of_forall fun i =>
      (region_value_reroot v hv X Y U hu hx hy f n mx my cx cy cc N hn hc i s A).symm)
  exact ⟨aux _ (fun _ => vn_commute_mono le_sup_right)
    (fun i t => (region_covariance X Y U hx hy f n i t).1) test.2.1,
    aux _ (fun _ => vn_commute_mono (sup_le_sup (sitesJoin_mono X (Set.subset_univ _)) le_rfl))
      (fun i t => (region_covariance X Y U hx hy f n i t).2) test.2.2.1⟩
end
end Entropy
