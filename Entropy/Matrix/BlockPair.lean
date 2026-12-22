import Entropy.Matrix.PointwiseSplit
import Entropy.Matrix.RegionTree
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (v : H) (X Y : G → VonNeumannAlgebra H) (f : ℕ → G) (n : ℕ)
  (N : (RankTwo → G) → VonNeumannAlgebra H) (i : RankTwo → G)

def blockSites (s : RankTwo) := sitesJoin X (imageBlock f n i s)

def blockPair (F : Finset (RankTwo ⊕ RankTwo)) :=
  siteConditional v (splitSites (blockSites X f n i) (blockSites Y f n i)) F (N i)

def sideBlock (A : Finset RankTwo) :=
  siteConditional v X (A.biUnion (imageBlock f n i)) (N i ⊔ sitesJoin Y (enlargement f i n))

theorem block_sites_full : sitesJoin (blockSites X f n i) Set.univ =
    sitesJoin X (enlargement f i n) := by
  unfold blockSites
  rw [grouped_join]
  simp only [Set.mem_univ,Set.iUnion_true,image_blocks_cover]

theorem block_pair_eval (A B : Finset RankTwo) :
    blockPair v X Y f n N i (A.disjSum B) =
    factorEntropy v (sitesJoin X (A.biUnion (imageBlock f n i)) ⊔
      sitesJoin Y (B.biUnion (imageBlock f n i))) (N i) := by
  rw [blockPair,disjSum_split,siteConditional,Finset.coe_union,sitesJoin_union,sites_map,sites_map]
  change factorEntropy v (sitesJoin (blockSites X f n i) A ⊔ sitesJoin (blockSites Y f n i) B) _ = _
  unfold blockSites
  rw [grouped_finite_join,grouped_finite_join]

theorem block_union_subset (A : Finset RankTwo) :
    ↑(A.biUnion (imageBlock f n i)) ⊆ enlargement f i n := by
  rw [← image_blocks_cover f n i]
  intro x h
  obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp h
  exact Set.mem_iUnion.mpr ⟨t,ht⟩

omit [DecidableEq G] [Group G] in
theorem mixed_sites_commute (cc : ∀ j k, X j ≤ (Y k).commutant) (A B : Set G) :
    sitesJoin X A ≤ (sitesJoin Y B).commutant :=
  (sitesJoin_le X).mpr fun j _ =>
    vn_commute_flip ((sitesJoin_le Y).mpr fun k _ => vn_commute_flip (cc j k))

theorem block_pair_limits [Nontrivial H] (hv : ‖v‖ = 1)
    (mx : ∀ j, matrixFactor (X j)) (my : ∀ j, matrixFactor (Y j))
    (cx : ∀ j k, j ≠ k → X j ≤ (X k).commutant)
    (cy : ∀ j k, j ≠ k → Y j ≤ (Y k).commutant)
    (cc : ∀ j k, X j ≤ (Y k).commutant) (hi : Injective i)
    (hn : N i ≤ (sitesJoin X (enlargement f i n) ⊔ sitesJoin Y (enlargement f i n)).commutant) :
    let L := blockPair v X Y f n N i
    Submodular L ∧ Conditional (fun B A => pairEval L A B) (sideBlock v X Y f n N i) ∧
      Conditional (pairEval L) (sideBlock v Y X f n N i) ∧ pairEval L ∅ ∅ = 0 := by
  have h := pointwise_split (blockSites X f n i) (blockSites Y f n i) (N i) v hv
    (fun _ => finite_sites_factor X mx cx _) (fun _ => finite_sites_factor Y my cy _)
    (fun _ _ h => sitesJoin_commute X cx (Finset.disjoint_coe.mpr (image_blocks_disjoint f n i hi h)))
    (fun _ _ h => sitesJoin_commute Y cy (Finset.disjoint_coe.mpr (image_blocks_disjoint f n i hi h)))
    (fun _ _ => mixed_sites_commute X Y cc _ _)
    (by rw [split_full,block_sites_full,block_sites_full]; exact hn)
  simp only [block_sites_full] at h
  have e (W : G → VonNeumannAlgebra H) (A : Finset RankTwo) :
      sitesJoin (blockSites W f n i) A = sitesJoin W (A.biUnion (imageBlock f n i)) :=
    grouped_finite_join W _ A
  simp only [siteConditional,e] at h
  exact h
end
end Entropy
