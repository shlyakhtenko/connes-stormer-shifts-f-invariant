import Entropy.Matrix.SplitSites

namespace Entropy
open VonNeumannAlgebra Function
noncomputable section
set_option maxHeartbeats 1200000
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [DecidableEq ι]
  (X Y : FreeGroup ι → VonNeumannAlgebra H)
  (v : H) (hv : ‖v‖ = 1)
  (mx : ∀ i, matrixFactor (X i)) (my : ∀ i, matrixFactor (Y i))
  (cx : ∀ i k, i ≠ k → X i ≤ (X k).commutant)
  (cy : ∀ i k, i ≠ k → Y i ≤ (Y k).commutant)
  (cc : ∀ i k, X i ≤ (Y k).commutant)
  (U : FreeGroup ι → H ≃ₗᵢ[ℂ] H) (hu : ∀ g, U g v = v)
  (hx : ∀ g i, carriesVN (U g).conjStarAlgEquiv (X i) (X (g * i)))
  (hy : ∀ g i, carriesVN (U g).conjStarAlgEquiv (Y i) (Y (g * i)))

include hv mx my cx cy cc hu hx hy in
theorem split_exchange (N : VonNeumannAlgebra H)
    (hn : N ≤ (sitesJoin (splitSites X Y) Set.univ).commutant)
    (hs : siteScope (splitSites X Y) N)
    (hk : ∀ g, carriesVN (U g).conjStarAlgEquiv N N)
    (s t : ℝ)
    (h₁ : ∀ A : Finset (FreeGroup ι), siteConditional v X A ⊥ = size A * s)
    (h₂ : ∀ A : Finset (FreeGroup ι), siteConditional v Y A ⊥ = size A * t) :
    ExchangeSide (fun A => siteConditional v (splitSites X Y) A N)
      (fun A => siteConditional v X A (N ⊔ sitesJoin Y Set.univ))
      (fun A => siteConditional v Y A (N ⊔ sitesJoin X Set.univ)) s t := by
  let W := splitSites X Y
  have hw : ∀ i, matrixFactor (W i) := Sum.rec mx my
  have hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant := by
    rintro (i|i) (k|k) h
    · exact cx i k (fun e => h (congrArg Sum.inl e))
    · exact cc i k
    · exact vn_commute_flip (cc k i)
    · exact cy i k (fun e => h (congrArg Sum.inr e))
  have hi (g) : ∀ i, carriesVN (U g).conjStarAlgEquiv (W i) (W (simultaneous g i)) :=
    Sum.rec (hx g) (hy g)
  have laws := variational_site_laws v hv W hw hc
  have he (j : FreeGroup ι ↪ (FreeGroup ι ⊕ FreeGroup ι)) :
      sitesJoin W (Set.range j) = sitesJoin (fun i => W (j i)) Set.univ := by
    rw [← sites_image W j Set.univ,Set.image_univ]
  have hsub : siteConditional v W {Sum.inl 1} N ≤ s := by
    refine (conditioning_bounds W _ laws N _ (condition_sites W N hn _)).2.trans ?_
    have eq := sites_map W Embedding.inl ({1} : Finset (FreeGroup ι))
    rw [Finset.map_singleton] at eq
    unfold siteConditional
    erw [eq]
    simpa [siteConditional,size] using (h₁ {1}).le
  have hl (A : Finset (FreeGroup ι)) :
      0 ≤ excess (sideEntropy W N v Embedding.inr Embedding.inl) t A := by
    have hd : Disjoint (↑(A.map (Embedding.inr : FreeGroup ι ↪ (FreeGroup ι ⊕ FreeGroup ι))) : Set (FreeGroup ι ⊕ FreeGroup ι))
        (Set.range (Embedding.inl : FreeGroup ι ↪ (FreeGroup ι ⊕ FreeGroup ι))) := by
      simp [Set.disjoint_left]
    have hh := (conditioning_bounds W _ laws _ _ (condition_disjoint W _ laws N hn hd)).1
    have h0 : siteConditional v W (A.map Embedding.inr) ⊥ = size A * t := by
      rw [siteConditional,sites_map]
      exact h₂ A
    rw [h0] at hh
    change 0 ≤ siteConditional v W (A.map Embedding.inr) (N ⊔ sitesJoin W (Set.range (Embedding.inl : FreeGroup ι ↪ (FreeGroup ι ⊕ FreeGroup ι)))) + size A * t
    linarith
  have Hs := spatial_exchange W N v hv hw hc hn hs U hu hi hk s t hsub hl
  unfold sideEntropy at Hs
  simp only [siteConditional,sites_map,he] at Hs
  exact Hs

end
end Entropy
