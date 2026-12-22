import Entropy.Matrix.EmbeddedLimit
import Entropy.Matrix.GeneralSites
import Entropy.Matrix.SplitExchange
import Entropy.Matrix.MeanExchange
namespace Entropy
open VonNeumannAlgebra Filter Topology
noncomputable section
set_option maxHeartbeats 700000
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq G] [DecidableEq K]
  (W : K → VonNeumannAlgebra H) (N : VonNeumannAlgebra H)

variable [Nontrivial H] (v : H) (hv : ‖v‖ = 1)
  (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
  (hn : N ≤ (sitesJoin W Set.univ).commutant)

omit [DecidableEq G] in
include hv hw hc hn in
theorem general_site_difference_limit (j : G ↪ K) (A : Finset K)
    (hd : Disjoint (A : Set K) (Set.range j)) :
    Tendsto (fun B : Finset G => siteConditional v W (A ∪ B.map j) N -
      siteConditional v W (B.map j) N) atTop
      (𝓝 (siteConditional v W A (N ⊔ sitesJoin W (Set.range j)))) := by
  let M := fun B : Finset G => N ⊔ sitesJoin W (B.map j)
  have hm : Monotone M := fun _ _ h =>
    sup_le_sup le_rfl (sitesJoin_mono W (Finset.coe_subset.mpr (Finset.map_subset_map.mpr h)))
  have hl := general_site_laws v hv W hw hc
  have ha := condition_disjoint W _ hl N hn hd
  have ht := partition_conditioning v hv _ (finite_sites_factor W hw hc A) M hm _
    (embedded_exhaustion W N j) (vn_commute_flip ha)
  refine ht.congr (fun B => ?_)
  have hb : Disjoint A (B.map j) := Finset.disjoint_coe.mp (hd.mono_right (by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact Set.mem_range_self a))
  rw [hl.chain _ _ N trivial hb (condition_sites W N hn _),add_sub_cancel_left]
  rfl

end
end Entropy

namespace Entropy
open VonNeumannAlgebra Function Finset
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  (X Y : RankTwo → VonNeumannAlgebra H) (N : VonNeumannAlgebra H) (v : H)
  (hv : ‖v‖ = 1)
  (mx : ∀ i, matrixFactor (X i)) (my : ∀ i, matrixFactor (Y i))
  (cx : ∀ i k, i ≠ k → X i ≤ (X k).commutant)
  (cy : ∀ i k, i ≠ k → Y i ≤ (Y k).commutant)
  (cc : ∀ i k, X i ≤ (Y k).commutant)

include hv mx my cx cy cc in
theorem pointwise_split (hn : N ≤ (sitesJoin (splitSites X Y) Set.univ).commutant) :
    let L := fun F => siteConditional v (splitSites X Y) F N
    Submodular L ∧
    Conditional (fun B A => pairEval L A B)
      (fun A => siteConditional v X A (N ⊔ sitesJoin Y Set.univ)) ∧
    Conditional (pairEval L)
      (fun A => siteConditional v Y A (N ⊔ sitesJoin X Set.univ)) ∧
    pairEval L ∅ ∅ = 0 := by
  let W := splitSites X Y
  have hw : ∀ i, matrixFactor (W i) := Sum.rec mx my
  have hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant := by
    rintro (i|i) (k|k) h
    · exact cx i k (fun e => h (congrArg Sum.inl e))
    · exact cc i k
    · exact vn_commute_flip (cc k i)
    · exact cy i k (fun e => h (congrArg Sum.inr e))
  have laws := general_site_laws v hv W hw hc
  have he (j : RankTwo ↪ (RankTwo ⊕ RankTwo)) :
      sitesJoin W (Set.range j) = sitesJoin (fun i => W (j i)) Set.univ := by
    rw [← sites_image W j Set.univ,Set.image_univ]
  refine ⟨conditioned_submodular W _ laws N hn trivial,?_,?_,?_⟩
  · intro A
    simp only [pairEval,disjSum_split,map_empty,empty_union]
    have h := general_site_difference_limit W N v hv hw hc hn Embedding.inr (A.map Embedding.inl)
      (by simp [Set.disjoint_left])
    rw [he] at h
    simp only [siteConditional,sites_map] at h ⊢
    exact h
  · intro B
    simp only [pairEval,disjSum_split,map_empty,union_empty]
    simp_rw [union_comm _ (B.map Embedding.inr)]
    have h := general_site_difference_limit W N v hv hw hc hn Embedding.inl (B.map Embedding.inr)
      (by simp [Set.disjoint_left])
    rw [he] at h
    simp only [siteConditional,sites_map] at h ⊢
    exact h
  simpa only [pairEval,empty_disjSum,map_empty] using laws.empty N
end
end Entropy
