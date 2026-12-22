import Entropy.Matrix.PartitionDensity
import Entropy.Matrix.TwoSite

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
theorem channel_upper
    {I : Finset (FreeGroup ι) → Type} [∀ A, Fintype (I A)] [∀ A, DecidableEq (I A)]
    [∀ A, Nonempty (I A)] [∀ B, Nonempty (K B)] {M : AlgebraData}
    (p : VectorPairing M H) (u : ChannelFamily M I) (w : ChannelFamily M K)
    (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
    (hi : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
    (hu : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (ht : ∀ g, Translates w (Equiv.mulLeft g) (α g))
    (g : ∀ A, Matrix (I A) (I A) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hg : ∀ A : Finset (FreeGroup ι), representsFactor (sitesJoin W A) (g A))
    (hp : ∀ A B i j a b, p.form (u.ch A (Matrix.single j i 1)) (w.ch B (Matrix.single a b 1)) =
      if a = b then vecForm v (siteUnit (g A) j i * projectionAtom (P B) a) else 0)
    (hz : spectralSum (branchMass (P ∅) v) = 0) :
    Entropy.f (ι := ι) (fun B => spectralSum (branchMass (P B) v)) ≤
      Entropy.f (ι := ι) (fun A => vonEntropy (vectorDensity (g A) v hv)) := by
  have hmarg (A : Finset (FreeGroup ι)) :
      siteConditional v W A ⊥ = vonEntropy (vectorDensity (g A) v hv) := by
    have hb : sitesJoin W A ≤ (⊥ : VonNeumannAlgebra H).commutant := vn_commute_flip bot_le
    rw [siteConditional,factor_entropy_eq (g A) (hg A) v hv hb,traceConditional,sup_bot_eq,
      matrix_divergence (g A) (hg A) v hv,sub_sub_cancel]
  simp_rw [← hmarg]
  refine partition_upper v hv W hw hc P N hn hs he hm hy (twoSiteEntropy p u w)
    (twoSite_submodular p u w)
    (fun t => twoSite_invariant p u w (Equiv.mulLeft t) (α t) (hi t) (hu t) (ht t)) ?_ hz
  intro A B
  have hb : partitionAlgebra (P B) ≤ N := by
    rw [← hs]
    exact le_sSup (mem_range_self B)
  have ha : sitesJoin W A ≤ (partitionAlgebra (P B)).commutant := by
    apply le_trans _ (vn_commute_mono hb)
    apply le_trans _ (vn_commute_flip (complementary_commutes W N N hm))
    exact sitesJoin_mono W (Set.subset_univ _)
  rw [pairEval,twoSite_eval]
  exact partition_density (P B) v hv (g A) (hg A) ha _ (hp A B)

end
end Entropy
