import Entropy.Matrix.MeanRegion
import Entropy.Matrix.GroupedSites
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function FreeGroup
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
    (cx : ∀ i k, i ≠ k → X i ≤ (X k).commutant)
    (cy : ∀ i k, i ≠ k → Y i ≤ (Y k).commutant)
    (cc : ∀ i k, X i ≤ (Y k).commutant)

include hu hv hx hy cx cy cc in
theorem region_tree (d b : ℕ) (mx : ∀ i, matrixSizeLE d (X i))
    (my : ∀ i, matrixSizeLE b (Y i)) (hf : f 0 = 1) (hn : 0 < n) :
    let h := fun N A => ∫ i, regionValue v X Y f n N A i ∂r.law
    let a := h (regionP X Y f n)
    let c := h (regionQ X Y f n)
    (∀ m, 0 ≤ F shift (fun A => a A + c A) (ball (Fin 2) m)) ∧
      Entropy.f a ≠ ⊥ ∧ Entropy.f c ≠ ⊥ ∧ 0 ≤ Entropy.f a + Entropy.f c := by
  letI := r.probability
  let D := fun j => X j ⊔ Y j
  let W := fun i s => sitesJoin D (imageBlock f n i s)
  let P := regionP X Y f n
  let Q := regionQ X Y f n
  have ax := fun j => size_le_factor (mx j)
  have ay := fun j => size_le_factor (my j)
  have hc := diagonal_commutes X Y cx cy cc
  have hm := fun A => enlargement_entropy v hv X Y ax ay cx cy cc f n A
  have hi := mean_region_invariance v hv X Y U hu hx hy f n r ax ay cx cy cc
  have he (N : (RankTwo → G) → VonNeumannAlgebra H) (i) (A : Finset RankTwo) :
      randomSite v W N i A = regionValue v X Y f n N A i := by
    unfold randomSite siteConditional W D regionValue
    rw [grouped_finite_join,diagonal_sites]
  have hk (i) : sitesJoin (W i) Set.univ =
      sitesJoin X (enlargement f i n) ⊔ sitesJoin Y (enlargement f i n) := by
    unfold W D
    rw [grouped_join]
    simp only [Set.mem_univ,Set.iUnion_true,image_blocks_cover,diagonal_sites]
  have hs : ∀ᵐ i ∂r.law, (∀ s, matrixSizeLE ((d*b)^n) (W i s)) ∧
      (∀ s t, s ≠ t → W i s ≤ (W i t).commutant) ∧
      P i = (Q i ⊔ sitesJoin (W i) Set.univ).commutant ∧
      Q i = (P i ⊔ sitesJoin (W i) Set.univ).commutant := by
    filter_upwards [r.injective] with i hi'
    rw [hk]
    refine ⟨?_,fun s t h => sitesJoin_commute D hc
      (Finset.disjoint_coe.mpr (image_blocks_disjoint f n i hi' h)),rfl,(hm ∅).1 i⟩
    intro s
    have z := image_block_size f n i s hn hf
    obtain ⟨I,fi,di,ni,q,hq,hI⟩ := size_finite_join D
      (fun j => size_join (mx j) (my j) (cc j j)) hc (imageBlock f n i s) ⟨_,z.1⟩
    obtain ⟨J,fj,dj,nj,_,_,hj⟩ := size_join (mx 1) (my 1) (cc 1 1)
    have hpos : 0 < d*b := lt_of_lt_of_le Fintype.card_pos hj
    exact ⟨I,fi,di,ni,q,hq,hI.trans (Nat.pow_le_pow_right hpos z.2)⟩
  have result := averaged_tree r.law v hv W P Q _ hs
    (fun A => by simp_rw [he]; exact (hm A).2.1)
    (fun A => by simp_rw [he]; exact (hm A).2.2.1)
    (fun g A => by simp only [meanSite,he]; exact (hi g A).1)
    (fun g A => by simp only [meanSite,he]; exact (hi g A).2)
  have eq (N : (RankTwo → G) → VonNeumannAlgebra H) :
      meanSite r.law (randomSite v W N) = fun A => ∫ i, regionValue v X Y f n N A i ∂r.law := by
    funext A
    simp only [meanSite,he]
  rw [eq P,eq Q] at result
  exact result
end
end Entropy
