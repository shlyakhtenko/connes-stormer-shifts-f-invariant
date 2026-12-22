import Entropy.Matrix.EmbeddedLimit

namespace Entropy
open VonNeumannAlgebra Function Finset
noncomputable section
set_option maxHeartbeats 900000
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [DecidableEq ι]
variable (W : (FreeGroup ι) ⊕ (FreeGroup ι) → VonNeumannAlgebra H) (N : VonNeumannAlgebra H)
  (v : H) (hv : ‖v‖ = 1)
  (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
  (hn : N ≤ (sitesJoin W Set.univ).commutant) (hs : siteScope W N)

def sideEntropy (i j : (FreeGroup ι) ↪ ((FreeGroup ι) ⊕ (FreeGroup ι))) (A : Finset (FreeGroup ι)) :=
  siteConditional v W (A.map i) (N ⊔ sitesJoin W (Set.range j))

theorem disjSum_split (A B : Finset (FreeGroup ι)) :
    A.disjSum B = A.map Embedding.inl ∪ B.map Embedding.inr := by
  ext x
  simp [Finset.mem_disjSum]

include hv hw hc hn hs in
theorem spatial_exchange (U : (FreeGroup ι) → H ≃ₗᵢ[ℂ] H) (hu : ∀ g, U g v = v)
    (h : ∀ g i, carriesVN (U g).conjStarAlgEquiv (W i) (W (simultaneous g i)))
    (hk : ∀ g, carriesVN (U g).conjStarAlgEquiv N N)
    (s t : ℝ)
    (h₁ : siteConditional v W {Sum.inl 1} N ≤ s)
    (h₂ : ∀ A : Finset (FreeGroup ι), 0 ≤ excess (sideEntropy W N v Embedding.inr Embedding.inl) t A) :
    ExchangeSide (fun A => siteConditional v W A N)
      (sideEntropy W N v Embedding.inl Embedding.inr)
      (sideEntropy W N v Embedding.inr Embedding.inl) s t := by
  have laws := variational_site_laws v hv W hw hc
  refine ⟨conditioned_submodular W _ laws N hn hs,
    fun g => spatial_site_invariant v hv W hw hc (U g) (hu g) (simultaneous g) (h g) N hn (hk g),
    ?_,?_,?_,?_,h₂⟩
  · intro A
    simp only [pairEval,disjSum_split,map_empty,empty_union]
    exact site_difference_limit W N v hv hw hc hn hs Embedding.inr (A.map Embedding.inl)
      (by simp [Set.disjoint_left])
  · intro B
    simp only [pairEval,disjSum_split,map_empty,union_empty]
    simp_rw [union_comm _ (B.map Embedding.inr)]
    exact site_difference_limit W N v hv hw hc hn hs Embedding.inl (B.map Embedding.inr)
      (by simp [Set.disjoint_left])
  · simpa only [pairEval,empty_disjSum,map_empty] using laws.empty N
  · simpa [pairEval,disjSum_empty] using h₁

end
end Entropy
