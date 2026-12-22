import Entropy.Matrix.BlockPair
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (v : H) (X Y : G → VonNeumannAlgebra H) (f : ℕ → G) (n : ℕ)
  (N : (RankTwo → G) → VonNeumannAlgebra H) (i : RankTwo → G)

variable [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

theorem block_union_measurable (A : Finset RankTwo) (x : G) :
    Measurable (fun i => x ∈ A.biUnion (imageBlock f n i)) := by
  simp only [Finset.mem_biUnion]
  exact Measurable.exists fun s => measurable_const.and (image_block_measurable f n s x)

theorem block_pair_measurable
    (hm : MeasurableSide (splitSites X Y) (siteConditional v (splitSites X Y))
      (fun i => splitRegion (enlargement f i n) (enlargement f i n)) N) :
    (∀ F, Measurable (fun i => blockPair v X Y f n N i F)) ∧
    (∀ F, Measurable (fun i => blockPair v Y X f n N i F)) ∧
    (∀ A, Measurable (fun i => sideBlock v X Y f n N i A)) ∧
    (∀ A, Measurable (fun i => sideBlock v Y X f n N i A)) := by
  let Z := fun (A : Finset RankTwo) i => A.biUnion (imageBlock f n i)
  have both (A B : Finset RankTwo) :
      Measurable (fun i => factorEntropy v (sitesJoin X (Z A i) ⊔ sitesJoin Y (Z B i)) (N i)) := by
    have h := hm.1 (fun i => (Z A i).disjSum (Z B i)) (by
      rintro (x|x)
      · simpa only [inl_mem_disjSum] using block_union_measurable f n A x
      simpa only [inr_mem_disjSum] using block_union_measurable f n B x) (by
      rintro i (x|x) hx
      · exact Or.inl ⟨x,block_union_subset f n i A (inl_mem_disjSum.mp hx),rfl⟩
      exact Or.inr ⟨x,block_union_subset f n i B (inr_mem_disjSum.mp hx),rfl⟩)
    have e (C D : Finset G) : C.disjSum D = C.map Embedding.inl ∪ D.map Embedding.inr := by
      ext x
      simp [Finset.mem_disjSum]
    simp only [siteConditional,e,Finset.coe_union,sitesJoin_union,sites_map] at h
    exact h
  have sides (A) := random_entropy_tests v X Y (fun i => enlargement f i n)
    (fun x => (measurable_set_mem x).comp (measurable_enlargement f n)) N hm (Z A)
    (block_union_measurable f n A) (fun i => block_union_subset f n i A)
  refine ⟨?_,?_,fun A => (sides A).2.1,fun A => (sides A).2.2⟩
  · intro F
    rw [← F.toLeft_disjSum_toRight]
    simp_rw [block_pair_eval]
    exact both _ _
  intro F
  rw [← F.toLeft_disjSum_toRight]
  simp_rw [block_pair_eval,sup_comm (sitesJoin Y _) (sitesJoin X _)]
  exact both _ _
end
end Entropy
