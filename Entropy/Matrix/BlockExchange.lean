import Entropy.Matrix.BlockBounds
import Entropy.Matrix.BlockInvariance
import Entropy.Matrix.BlockMeasurable
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (v : H) (X Y : G → VonNeumannAlgebra H) (f : ℕ → G) (n : ℕ)
  (N : (RankTwo → G) → VonNeumannAlgebra H)

variable [Nontrivial H] (hv : ‖v‖ = 1)
  (mx : ∀ j, matrixFactor (X j)) (my : ∀ j, matrixFactor (Y j))
  (cx : ∀ j k, j ≠ k → X j ≤ (X k).commutant)
  (cy : ∀ j k, j ≠ k → Y j ≤ (Y k).commutant)
  (cc : ∀ j k, X j ≤ (Y k).commutant)
  (hn : ∀ i, N i ≤ (sitesJoin X (enlargement f i n) ⊔ sitesJoin Y (enlargement f i n)).commutant)
  (s t : ℝ) (hs : ∀ A, siteConditional v X A ⊥ = size A * s)
  (ht : ∀ A, siteConditional v Y A ⊥ = size A * t)

variable [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableMul₂ G] [MeasurableInv G] (r : GaboriauLyonsInput G)
  (hf : f 0 = 1) (hp : 0 < n)
  (U : G → H ≃ₗᵢ[ℂ] H) (hu : ∀ g, U g v = v)
  (hx : ∀ g i, carriesVN (U g).conjStarAlgEquiv (X i) (X (g * i)))
  (hy : ∀ g i, carriesVN (U g).conjStarAlgEquiv (Y i) (Y (g * i)))

include hv mx my cx cy cc hn hs ht hf hp hu hx hy in
theorem block_exchange
    (hc : ∀ i a, carriesVN (U (i a)⁻¹).conjStarAlgEquiv (N i) (N (rerootMap a i)))
    (hm : ∀ F, Measurable (fun i => blockPair v X Y f n N i F))
    (ha : ∀ A, Measurable (fun i => sideBlock v X Y f n N i A))
    (hb : ∀ A, Measurable (fun i => sideBlock v Y X f n N i A)) :
    let L := blockPair v X Y f n N
    let c := sideBlock v X Y f n N
    let d := sideBlock v Y X f n N
    ExchangeSide (meanSite r.law L) (meanSite r.law c) (meanSite r.law d)
      (blockMean f n r * s) (blockMean f n r * t) ∧
    (∀ A, Integrable (fun i => d i A) r.law) := by
  intro L c d
  letI := r.probability
  have hi (A : Finset RankTwo) : Integrable (fun i => size (A.biUnion (imageBlock f n i))) r.law := by
    apply Integrable.mono' (integrable_const ((A.card : ℝ) * n))
      (measurable_block_union f n A size).aestronglyMeasurable
    filter_upwards with i
    unfold size
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hb : (A.biUnion (imageBlock f n i)).card ≤ A.card * n := by
      refine Finset.card_biUnion_le.trans ?_
      simpa using (Finset.sum_le_sum (s := A) (f := fun s => (imageBlock f n i s).card)
        (g := fun _ => n) (fun s _ => (image_block_size f n i s hp hf).2))
    exact_mod_cast hb
  have hrev (i) : N i ≤ (sitesJoin Y (enlargement f i n) ⊔ sitesJoin X (enlargement f i n)).commutant :=
    by rw [sup_comm]; exact hn i
  have hd := side_block_bound v Y X f n N hv my cy (fun j k => vn_commute_flip (cc k j)) hrev t ht
  have id' (A) : Integrable (fun i => d i A) r.law :=
    Integrable.mono' ((hi A).mul_const t) (hb A).aestronglyMeasurable
      (Filter.Eventually.of_forall fun i => hd i A)
  have il (F) : Integrable (fun i => L i F) r.law := by
    rw [← F.toLeft_disjSum_toRight]
    exact Integrable.mono' (((hi _).mul_const t).add ((hi _).mul_const s))
      (hm _).aestronglyMeasurable (Filter.Eventually.of_forall fun i =>
        block_pair_bound v X Y f n N hv mx my cx cy cc hn s t hs ht i _ _)
  refine ⟨mean_exchange_side r.law L c d _ _ il (fun A =>
    Integrable.mono' ((hi A).mul_const s) (ha A).aestronglyMeasurable
      (Filter.Eventually.of_forall fun i => side_block_bound v X Y f n N hv mx cx cc hn s hs i A))
    id' ?_ (mean_block_invariance v hv X Y U hu hx hy f n r mx my cx cy cc N hn hc hm) ?_ ?_, id'⟩
  · filter_upwards [r.injective] with i hi'
    exact block_pair_limits v X Y f n N i hv mx my cx cy cc hi' (hn i)
  · have hroot : Integrable (fun i => ((imageBlock f n i 1).card : ℝ)) r.law := by
      simpa [size] using hi {1}
    unfold blockMean
    rw [← integral_mul_const]
    exact integral_mono (il _) (hroot.mul_const s)
      (fun i => block_pair_root_bound v X Y f n N hv mx cx hn s hs i)
  intro A
  rw [← (region_error_integral f n r d t hp hf A (id' A)).2]
  apply integral_nonneg
  intro i
  exact neg_le_iff_add_nonneg.mp (abs_le.mp (hd i A)).1
end
end Entropy
