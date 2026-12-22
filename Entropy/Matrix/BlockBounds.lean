import Entropy.Matrix.BlockPair
import Entropy.Matrix.RegionCancellation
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

include hv mx cx hs in
theorem marginal_block_bound (i : RankTwo → G) (A : Finset RankTwo) (M : VonNeumannAlgebra H)
    (hm : M ≤ (sitesJoin X (enlargement f i n)).commutant) :
    ‖siteConditional v X (A.biUnion (imageBlock f n i)) M‖ ≤
      size (A.biUnion (imageBlock f n i)) * s := by
  rw [Real.norm_eq_abs,← hs]
  exact abs_le.mpr (conditioning_bounds X _ (general_site_laws v hv X mx cx) M _
    (hm.trans (vn_commute_mono (sitesJoin_mono X (block_union_subset f n i A)))))

include hv mx cx hs cc hn in
theorem side_block_bound (i : RankTwo → G) (A : Finset RankTwo) :
    ‖sideBlock v X Y f n N i A‖ ≤ size (A.biUnion (imageBlock f n i)) * s :=
  marginal_block_bound v X f n hv mx cx s hs i A _
    (sup_le ((hn i).trans (vn_commute_mono le_sup_left))
      (vn_commute_flip (mixed_sites_commute X Y cc _ _)))

include hv mx my cx cy cc hn hs ht in
theorem block_pair_bound (i : RankTwo → G) (A B : Finset RankTwo) :
    ‖blockPair v X Y f n N i (A.disjSum B)‖ ≤
      size (B.biUnion (imageBlock f n i)) * t + size (A.biUnion (imageBlock f n i)) * s := by
  let Z := fun (C : Finset RankTwo) => C.biUnion (imageBlock f n i)
  have hx := sitesJoin_mono X (block_union_subset f n i A)
  have hy := sitesJoin_mono Y (block_union_subset f n i B)
  have h := (hn i).trans (vn_commute_mono (sup_le_sup hx hy))
  rw [block_pair_eval,factor_chain_general v (finite_sites_factor X mx cx (Z A))
    (finite_sites_factor Y my cy (Z B)) (mixed_sites_commute X Y cc _ _) (vn_commute_flip h) hv]
  exact (norm_add_le _ _).trans (add_le_add
    (marginal_block_bound v Y f n hv my cy t ht i B _ ((hn i).trans (vn_commute_mono le_sup_right)))
    (marginal_block_bound v X f n hv mx cx s hs i A _
      (sup_le (vn_commute_flip (mixed_sites_commute X Y cc _ _))
        ((hn i).trans (vn_commute_mono le_sup_left)))))

include hv mx cx hs hn in
theorem block_pair_root_bound (i : RankTwo → G) :
    blockPair v X Y f n N i (({1} : Finset RankTwo).disjSum ∅) ≤
      (imageBlock f n i 1).card * s := by
  have h := marginal_block_bound v X f n hv mx cx s hs i {1} (N i)
    ((hn i).trans (vn_commute_mono le_sup_left))
  rw [block_pair_eval]
  simpa [size,siteConditional,sitesJoin] using (le_trans (le_abs_self _) h)
end
end Entropy
