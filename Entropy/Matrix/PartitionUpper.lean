import Entropy.Matrix.PartitionExchange

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [Nontrivial H] (v : H) (hv : ‖v‖ = 1)
  {ι : Type} [Fintype ι] [DecidableEq ι]
variable (W : (FreeGroup ι) → VonNeumannAlgebra H)
  (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
  {K : (Finset (FreeGroup ι)) → Type} [∀ B, Fintype (K B)] [∀ B, DecidableEq (K B)]
  (P : ∀ B, LabelPartition (K B) (operatorData H))
  (N : VonNeumannAlgebra H)
  (hn : Monotone (fun B => partitionAlgebra (P B)))
  (hs : sSup (range (fun B => partitionAlgebra (P B))) = N)
  (he : partitionAlgebra (P ∅) = ⊥)
  (hm : N = (N ⊔ sitesJoin W univ).commutant)
  (hy : ∀ B i, ∃ y ∈ sitesJoin W univ, y v = projectionAtom (P B) i v ∧ star y = y)

set_option maxHeartbeats 450000 in
include hv hw hc hn hs he hm hy in
theorem partition_upper (L : Finset ((FreeGroup ι) ⊕ (FreeGroup ι)) → ℝ)
    (hl : Submodular L) (hi : ∀ g U, L (U.map (simultaneous g).toEmbedding) = L U)
    (hj : ∀ A B, pairEval L A B = partitionJoint (P B) v W A)
    (hz : spectralSum (branchMass (P ∅) v) = 0) :
    Entropy.f (ι := ι) (fun B => spectralSum (branchMass (P B) v)) ≤ Entropy.f (ι := ι) (fun A => siteConditional v W A ⊥) := by
  letI : Countable (FreeGroup ι) := Function.Injective.countable (FreeGroup.toWord_injective (α := ι))
  let M := fun B => partitionAlgebra (P B)
  have hp : partitionLimit N := by
    refine ⟨range M,range_nonempty M,?_,?_,hs⟩
    · rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
      exact ⟨_,mem_range_self (A ⊔ B),hn le_sup_left,hn le_sup_right⟩
    · rintro _ ⟨B,rfl⟩
      exact ⟨K B,inferInstance,inferInstance,P B,⊥,scalar_matrix_factor,bot_le,(bot_sup_eq _).symm⟩
  have ha : sitesJoin W univ ≤ N.commutant := vn_commute_flip (complementary_commutes W N N hm)
  have h₁ : Conditional (fun B A => pairEval L A B) (fun A => siteConditional v W A N) := by
    intro A
    have ha' : sitesJoin W (↑A : Set (FreeGroup ι)) ≤ N.commutant := by
      apply le_trans _ ha
      apply sitesJoin_mono
      exact Set.subset_univ _
    have ht := partition_conditioning (J := (Finset (FreeGroup ι))) v hv (sitesJoin W (↑A : Set (FreeGroup ι))) (finite_sites_factor W hw hc A)
      M hn N hs ha'
    refine ht.congr (fun B => ?_)
    simp only [hj,partitionJoint,siteConditional,Finset.coe_empty,sitesJoin_empty,
      factor_empty v hv,add_zero,add_sub_cancel_left,M]
  have h₂ : Conditional (pairEval L) (fun _ => 0) := by
    intro B
    have hb : M B ≤ N := hs ▸ le_sSup (mem_range_self (f := M) B)
    have ht := partition_prediction (P B) v hv W hw hc (le_trans ha (vn_commute_mono hb)) (hy B)
    simp only [hj,partitionJoint,hz,he,zero_add]
    exact ht
  obtain ⟨ht,_,_,_,h₃,h₄⟩ := exchange_exhaustions hl hi h₁ h₂
  have ht' := symmetric_tree v hv W hw hc N hm hp ht.2.2
  have hzero : Entropy.f (ι := ι) (fun _ => 0) ≤ 0 := by
    unfold f
    apply (iInf_le _ ⟨ball ι 0,ball_rooted 0⟩).trans
    simp [F]
  have hleft : (fun A => pairEval L A ∅) = (fun A => siteConditional v W A ⊥) := by
    funext A
    simp only [hj,partitionJoint,hz,he,zero_add]
  have hright : (fun B => pairEval L ∅ B) = (fun B => spectralSum (branchMass (P B) v)) := by
    funext B
    simp only [hj,partitionJoint,siteConditional,Finset.coe_empty,sitesJoin_empty,
      factor_empty v hv,add_zero]
  rw [← hleft,← hright]
  exact (le_add_of_nonneg_right ht').trans ((h₄.symm.trans h₃).le.trans
    (add_le_of_nonpos_right hzero))

end
end Entropy
