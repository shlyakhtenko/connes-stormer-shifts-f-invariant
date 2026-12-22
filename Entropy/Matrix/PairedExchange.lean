import Entropy.Matrix.SplitExchange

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


omit [Nontrivial H] in
theorem split_diagonal (N : VonNeumannAlgebra H) (A : Finset (FreeGroup ι)) :
    pairEval (fun B => siteConditional v (splitSites X Y) B N) A A =
      siteConditional v (fun i => X i ⊔ Y i) A N := by
  rw [pairEval,disjSum_split,siteConditional,siteConditional,Finset.coe_union,
    sitesJoin_union,sites_map,sites_map,diagonal_sites]
  rfl

omit [Nontrivial H] [DecidableEq ι] in
include cx cy cc in
theorem joined_commuting (i k) (h : i ≠ k) : X i ⊔ Y i ≤ (X k ⊔ Y k).commutant :=
  sup_le (vn_commute_flip (sup_le (vn_commute_flip (cx i k h)) (vn_commute_flip (cc i k))))
    (vn_commute_flip (sup_le (cc k i) (vn_commute_flip (cy i k h))))

include hv mx my cx cy cc hu hx hy in
theorem paired_exchange [Fintype ι] (s t : ℝ)
    (h₁ : ∀ A : Finset (FreeGroup ι), siteConditional v X A ⊥ = size A * s)
    (h₂ : ∀ A : Finset (FreeGroup ι), siteConditional v Y A ⊥ = size A * t) :
    let L := sitesJoin X Set.univ
    let M := sitesJoin Y Set.univ
    let Q := (L ⊔ M).commutant
    let P := vnCenter (L ⊔ M)
    let F := fun A => siteConditional v (splitSites Y X) A Q
    let K := fun A => siteConditional v (splitSites X Y) A P
    ExchangeSide F (fun A => siteConditional v Y A (Q ⊔ L))
      (fun A => siteConditional v X A (Q ⊔ M)) t s ∧
    ExchangeSide K (fun A => siteConditional v X A (P ⊔ M))
      (fun A => siteConditional v Y A (P ⊔ L)) s t ∧
    0 ≤ f (fun A => pairEval F A A) + f (fun A => pairEval K A A) := by
  intro L M Q P F K
  have hz (g) : carriesVN (U g).conjStarAlgEquiv (L ⊔ M) (L ⊔ M) :=
    (carries_sites X (Equiv.mulLeft g) (hx g)
      (Set.image_univ.trans (Equiv.mulLeft g).surjective.range_eq)).join
    (carries_sites Y (Equiv.mulLeft g) (hy g)
      (Set.image_univ.trans (Equiv.mulLeft g).surjective.range_eq))
  have hp : P ≤ Q := (center_pair (L ⊔ M)).1.le.trans (vn_commute_mono le_sup_right)
  have hq : sitesJoin (splitSites Y X) Set.univ = L ⊔ M :=
    (split_full Y X).trans (sup_comm M L)
  have hs : siteScope (splitSites Y X) Q :=
    Or.inr ⟨P,center_partition_limit _,by rw [hq]; exact hp,
      by rw [hq]; exact (center_pair _).2⟩
  have ht := spatial_center_sum v hv (fun i => X i ⊔ Y i)
    (fun i => join_matrix_factor (mx i) (my i) (cc i i))
    (joined_commuting X Y cx cy cc) U hu (fun g i => (hx g i).join (hy g i))
  refine ⟨split_exchange Y X v hv my mx cy cx (fun i k => vn_commute_flip (cc k i))
    U hu hy hx Q (by rw [hq]) hs (fun g => (hz g).commutant) t s h₂ h₁,
    split_exchange X Y v hv mx my cx cy cc U hu hx hy P
      (by rw [split_full]; exact hp) (Or.inl (center_partition_limit _)) (fun g => (hz g).center)
      s t h₁ h₂,?_⟩
  unfold F K
  simp only [split_diagonal]
  simp only [siteConditional,diagonal_sites] at ht ⊢
  simp_rw [sup_comm (sitesJoin Y _) (sitesJoin X _)]
  exact ht

end
end Entropy
