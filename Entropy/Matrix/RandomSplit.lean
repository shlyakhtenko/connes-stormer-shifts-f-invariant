import Entropy.Matrix.RandomComplement
import Entropy.Matrix.SplitSites

namespace Entropy
open VonNeumannAlgebra MeasureTheory Function
noncomputable section
set_option maxHeartbeats 1200000
variable {G Ω H : Type} [DecidableEq G] [Countable G] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  (v : H) (hv : ‖v‖ = 1) (X Y : G → VonNeumannAlgebra H)
  (mx : ∀ i, matrixFactor (X i)) (my : ∀ i, matrixFactor (Y i))
  (cx : ∀ i k, i ≠ k → X i ≤ (X k).commutant)
  (cy : ∀ i k, i ≠ k → Y i ≤ (Y k).commutant)
  (cc : ∀ i k, X i ≤ (Y k).commutant)

def splitRegion (U V : Set G) : Set (G ⊕ G) := Sum.inl '' U ∪ Sum.inr '' V

omit [DecidableEq G] [Countable G] [Nontrivial H] in
theorem split_region_join (U V : Set G) :
    sitesJoin (splitSites X Y) (splitRegion U V) = sitesJoin X U ⊔ sitesJoin Y V := by
  rw [splitRegion,sitesJoin_union,sites_image,sites_image]
  rfl

omit [DecidableEq G] [Countable G] in
theorem measurable_split_region (U V : Ω → Set G)
    (hu : ∀ x, Measurable (fun i => x ∈ U i)) (hv : ∀ x, Measurable (fun i => x ∈ V i)) :
    ∀ x, Measurable (fun i => x ∈ splitRegion (U i) (V i)) := by
  rintro (x|x)
  · simpa [splitRegion] using hu x
  simpa [splitRegion] using hv x

include hv mx my cx cy cc in
theorem random_split_sides (U : Ω → Set G) (hu : ∀ x, Measurable (fun i => x ∈ U i)) :
    let Q := fun i => (sitesJoin X Set.univ ⊔ sitesJoin Y (U i)).commutant
    let B := fun i => sitesJoin X (U i) ⊔ sitesJoin Y (U i)
    let P := fun i => (Q i ⊔ B i).commutant
    let V := fun i => splitRegion (U i) (U i)
    let W := splitSites X Y
    (∀ i, Q i = (P i ⊔ B i).commutant) ∧
    MeasurableSide W (siteConditional v W) V Q ∧ MeasurableSide W (siteConditional v W) V P := by
  intro Q B P V W
  let T := fun i => splitRegion Set.univ (U i)
  have hs (i) : V i ⊆ T i :=
    Set.union_subset_union (Set.image_mono (Set.subset_univ _)) (Set.Subset.refl _)
  have hw : ∀ i, matrixFactor (W i) := Sum.rec mx my
  have hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant := by
    rintro (i|i) (k|k) h
    · exact cx i k (fun e => h (congrArg Sum.inl e))
    · exact cc i k
    · exact vn_commute_flip (cc k i)
    · exact cy i k (fun e => h (congrArg Sum.inr e))
  have laws := general_site_laws v hv W hw hc
  constructor
  · intro i
    simpa only [Q,P,B,V,T,W,split_region_join] using complementary_cut W _ laws _ _ (hs i)
  simpa only [Q,P,B,V,T,W,split_region_join] using measurable_two_sides W _ laws V T
    (measurable_split_region U U hu hu)
    (measurable_split_region (fun _ => Set.univ) U (fun _ => measurable_const) hu) hs
end
end Entropy
