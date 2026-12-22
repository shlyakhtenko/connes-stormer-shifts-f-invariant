import Entropy.Matrix.RandomSplit
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function
noncomputable section
set_option maxHeartbeats 1200000
variable {G Ω H : Type} [DecidableEq G] [Countable G] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  (v : H) (hv : ‖v‖ = 1) (X Y : G → VonNeumannAlgebra H)

omit [Nontrivial H] [Countable G] in
theorem random_entropy_tests (U : Ω → Set G) (hu : ∀ x, Measurable (fun i => x ∈ U i))
    (N : Ω → VonNeumannAlgebra H)
    (hm : MeasurableSide (splitSites X Y) (siteConditional v (splitSites X Y))
      (fun i => splitRegion (U i) (U i)) N)
    (A : Ω → Finset G) (ha : ∀ x, Measurable (fun i => x ∈ A i))
    (hs : ∀ i, ↑(A i) ⊆ U i) :
    Measurable (fun i => factorEntropy v (sitesJoin X (A i) ⊔ sitesJoin Y (A i)) (N i)) ∧
    Measurable (fun i => siteConditional v X (A i) (N i ⊔ sitesJoin Y (U i))) ∧
    Measurable (fun i => siteConditional v Y (A i) (N i ⊔ sitesJoin X (U i))) := by
  let W := splitSites X Y
  let L := fun i => (A i).map (Embedding.inl : G ↪ G ⊕ G)
  let R := fun i => (A i).map (Embedding.inr : G ↪ G ⊕ G)
  have hl : ∀ x, Measurable (fun i => x ∈ L i) := by
    rintro (x|x)
    · simpa [L] using ha x
    simp [L]
  have hr : ∀ x, Measurable (fun i => x ∈ R i) := by
    rintro (x|x)
    · simp [R]
    simpa [R] using ha x
  have sl (i) : ↑(L i) ⊆ splitRegion (U i) (U i) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact Or.inl ⟨y,hs i hy,rfl⟩
  have sr (i) : ↑(R i) ⊆ splitRegion (U i) (U i) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact Or.inr ⟨y,hs i hy,rfl⟩
  have eL (i) : sitesJoin W (L i) = sitesJoin X (A i) := sites_map W Embedding.inl _
  have eR (i) : sitesJoin W (R i) = sitesJoin Y (A i) := sites_map W Embedding.inr _
  have h₀ : ∀ x, Measurable (fun _ : Ω => x ∈ (∅ : Set G)) := fun _ => measurable_const
  refine ⟨?_,?_,?_⟩
  · have h := hm.1 (fun i => L i ∪ R i) (fun x => by
      simp only [Finset.mem_union]; exact (hl x).or (hr x))
      (fun i => by rw [Finset.coe_union]; exact Set.union_subset (sl i) (sr i))
    change Measurable (fun i => factorEntropy v (sitesJoin W (↑(L i ∪ R i))) (N i)) at h
    simpa only [Finset.coe_union,sitesJoin_union,eL,eR] using h
  · have h := hm.2 L (fun i => splitRegion ∅ (U i)) hl
      (measurable_split_region _ _ h₀ hu) sl
      (fun i => Set.union_subset_union (Set.image_mono (Set.empty_subset _)) (Set.Subset.refl _))
      (fun i => by simp [L,splitRegion,Set.disjoint_left])
    have e (i) : sitesJoin W (splitRegion ∅ (U i)) = sitesJoin Y (U i) := by
      rw [show W = splitSites X Y from rfl,split_region_join,sitesJoin_empty,bot_sup_eq]
    change Measurable (fun i => factorEntropy v (sitesJoin W (L i))
      (N i ⊔ sitesJoin W (splitRegion ∅ (U i)))) at h
    simpa only [eL,e,siteConditional] using h
  have h := hm.2 R (fun i => splitRegion (U i) ∅) hr
    (measurable_split_region _ _ hu h₀) sr
    (fun i => Set.union_subset_union (Set.Subset.refl _) (Set.image_mono (Set.empty_subset _)))
    (fun i => by simp [R,splitRegion,Set.disjoint_left])
  have e (i) : sitesJoin W (splitRegion (U i) ∅) = sitesJoin X (U i) := by
    rw [show W = splitSites X Y from rfl,split_region_join,sitesJoin_empty,sup_bot_eq]
  change Measurable (fun i => factorEntropy v (sitesJoin W (R i))
    (N i ⊔ sitesJoin W (splitRegion (U i) ∅))) at h
  simpa only [eR,e,siteConditional] using h
end
end Entropy
