import Entropy.Matrix.BlockPair
namespace Entropy
open VonNeumannAlgebra
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (X Y : G → VonNeumannAlgebra H)
  (cx : ∀ j k, j ≠ k → X j ≤ (X k).commutant)
  (cy : ∀ j k, j ≠ k → Y j ≤ (Y k).commutant)
  (cc : ∀ j k, X j ≤ (Y k).commutant)

include cx cy cc in
theorem region_inclusions (V : Set G) :
    let Q := (sitesJoin X Set.univ ⊔ sitesJoin Y V).commutant
    let P := (Q ⊔ (sitesJoin X V ⊔ sitesJoin Y V)).commutant
    sitesJoin Y Set.univ ≤ Q ⊔ sitesJoin Y V ∧
    sitesJoin X Set.univ ≤ (Q ⊔ sitesJoin Y V).commutant ∧
    sitesJoin X Set.univ ≤ P ⊔ sitesJoin X V ∧
    sitesJoin Y Set.univ ≤ (P ⊔ sitesJoin X V).commutant := by
  intro Q P
  have hq : sitesJoin X Set.univ ≤ Q.commutant := vn_commute_flip (vn_commute_mono le_sup_left)
  have hy : sitesJoin Y Set.univ ≤ Q ⊔ sitesJoin Y V := by
    rw [← Set.compl_union_self V,sitesJoin_union]
    apply sup_le_sup _ le_rfl
    apply vn_commute_flip
    exact sup_le (mixed_sites_commute X Y cc _ _)
      (sitesJoin_commute Y cy disjoint_compl_right)
  have hp : sitesJoin Y Set.univ ≤ P.commutant :=
    hy.trans (vn_commute_flip (vn_commute_mono (sup_le_sup le_rfl le_sup_right)))
  refine ⟨hy,vn_commute_flip (sup_le (vn_commute_flip hq)
    (vn_commute_flip (mixed_sites_commute X Y cc _ _))),?_,
    vn_commute_flip (sup_le (vn_commute_flip hp) (mixed_sites_commute X Y cc _ _))⟩
  rw [← Set.compl_union_self V,sitesJoin_union]
  apply sup_le_sup _ le_rfl
  apply vn_commute_flip
  exact sup_le (vn_commute_flip ((sitesJoin_mono X (Set.subset_univ _)).trans hq))
    (sup_le (sitesJoin_commute X cx disjoint_compl_right)
      (vn_commute_flip (mixed_sites_commute X Y cc _ _)))
end
end Entropy
