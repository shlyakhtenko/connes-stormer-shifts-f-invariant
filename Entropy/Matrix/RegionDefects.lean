import Entropy.Matrix.BlockExchange
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (v : H) (X Y : G → VonNeumannAlgebra H) (f : ℕ → G) (n : ℕ)

variable [Nontrivial H] (hv : ‖v‖ = 1)
  (cx : ∀ j k, j ≠ k → X j ≤ (X k).commutant)
  (cy : ∀ j k, j ≠ k → Y j ≤ (Y k).commutant)
  (cc : ∀ j k, X j ≤ (Y k).commutant)
  (s t : ℝ) (hs : ∀ A, siteConditional v X A ⊥ = size A * s)
  (ht : ∀ A, siteConditional v Y A ⊥ = size A * t)

variable [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableMul₂ G] [MeasurableInv G] (r : GaboriauLyonsInput G)
  (hf : f 0 = 1) (hp : 0 < n)
  (U : G → H ≃ₗᵢ[ℂ] H) (hu : ∀ g, U g v = v)
  (hx : ∀ g i, carriesVN (U g).conjStarAlgEquiv (X i) (X (g * i)))
  (hy : ∀ g i, carriesVN (U g).conjStarAlgEquiv (Y i) (Y (g * i)))

include hv cx cy cc hs ht hf hp hu hx hy in
theorem region_defects_vanish (d b : ℕ) (mx : ∀ j, matrixSizeLE d (X j))
    (my : ∀ j, matrixSizeLE b (Y j)) (C : ℝ) (hc : 0 ≤ C) :
    let D := sideBlock v X Y f n (regionQ X Y f n)
    let B := sideBlock v Y X f n (regionP X Y f n)
    (∀ A, ∀ᵐ i ∂r.law, 0 ≤ regionError f n D s A i ∧ 0 ≤ regionError f n B t A i ∧
      regionError f n D s A i + regionError f n B t A i ≤
        C * Real.log (1 + size (A.biUnion (imageBlock f n i)))) →
    ∀ᵐ i ∂r.law, ∀ A, regionError f n D s A i = 0 ∧ regionError f n B t A i = 0 := by
  intro D B he
  let Q := regionQ X Y f n
  let P := regionP X Y f n
  let ax := fun j => size_le_factor (mx j)
  let ay := fun j => size_le_factor (my j)
  obtain ⟨_,hq,hp'⟩ := random_split_sides v hv X Y ax ay cx cy cc (fun i => enlargement f i n)
    (fun x => (measurable_set_mem x).comp (measurable_enlargement f n))
  have mq := block_pair_measurable v X Y f n Q hq
  have mp := block_pair_measurable v X Y f n P hp'
  have cov := region_covariance X Y U hx hy f n
  have a := block_exchange v Y X f n Q hv ay ax cy cx (fun j k => vn_commute_flip (cc k j))
    (fun i => by rw [sup_comm]; exact vn_commute_mono (sup_le_sup (sitesJoin_mono X (Set.subset_univ _)) le_rfl)) t s ht hs r hf hp U hu hy hx
    (fun i g => (cov i g).2) mq.2.1 mq.2.2.2 mq.2.2.1
  have c := block_exchange v X Y f n P hv ax ay cx cy cc (fun _ => vn_commute_mono le_sup_right)
    s t hs ht r hf hp U hu hx hy (fun i g => (cov i g).1) mp.1 mp.2.2.1 mp.2.2.2
  refine region_cancellation f n r hp hf D B t s a.1 c.1 ?_ a.2 c.2 C hc he
  have h := (region_tree v hv X Y U hu hx hy f n r cx cy cc d b mx my hf hp).2.2.2
  rw [add_comm]
  simp only [pairEval,meanSite,block_pair_eval,sup_comm (sitesJoin Y _) (sitesJoin X _)]
  exact h
end
end Entropy
