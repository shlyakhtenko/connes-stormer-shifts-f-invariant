import Entropy.Matrix.DomainRates
import Entropy.Matrix.SpectralAction
namespace Entropy
open Matrix Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [DecidableEq ι] {M N : AlgebraData} {H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (p : VectorPairing M H) (q : VectorPairing N K)
  {Y Z : Finset (FreeGroup ι) → Type}
  [∀ A, Fintype (Y A)] [∀ A, DecidableEq (Y A)] [∀ A, Nonempty (Y A)]
  [∀ A, Fintype (Z A)] [∀ A, DecidableEq (Z A)] [∀ A, Nonempty (Z A)]
  (y : ChannelFamily N Y) (u : ChannelFamily M Y) (v : ChannelFamily M Z)
  (w : ∀ A B, Channel (fullMatrix (Y A × Z B)) M)

theorem domain_conditional_transfer
    (hw : ∀ A B i j, w A B (single i j 1) =
      u.ch A (single i.1 j.1 1) * v.ch B (single i.2 j.2 1))
    (hg : domainExhausts p (fun A => w A A)) (hy : domainExhausts q y.ch)
    (hz : ∀ F a b, a ≠ b → v.ch F (single a b 1) = 0)
    (hj : ∀ V A i j k l, p.form (u.ch V (single i j 1)) (u.ch A (single k l 1)) =
      q.form (y.ch V (single i j 1)) (y.ch A (single k l 1)))
    (hi : ∀ V A i j k l a b,
      p.form (u.ch V (single i j 1)) (u.ch A (single k l 1) * v.ch A (single a b 1)) =
        p.form (u.ch V (single i j 1)) (u.ch A (single k l 1)) * p.form (v.ch A (single a b 1)) 1)
    (hs : ∀ A, matrixSiteEntropy p (w A A) = matrixSiteEntropy q (y.ch A) + matrixSiteEntropy p (v.ch A))
    (V : Finset (FreeGroup ι)) :
    sInf (matrixTestValues p (u.ch V)) = sInf (matrixTestValues q (y.ch V)) := by
  have h (A) : jointDensity p (u.ch V) (u.ch A) = jointDensity q (y.ch V) (y.ch A) := by
    apply density_ext
    ext i j
    exact hj V A j.1 i.1 i.2 j.2
  have hv (A) (i j : Z A) : v.ch A (single i j 1) = v.ch A (single j i 1) := by
    by_cases he : i = j
    · rw [he]
    rw [hz A i j he,hz A j i (Ne.symm he)]
  refine tendsto_nhds_unique (hg (u.ch V)) ((hy (y.ch V)).congr ?_)
  intro A
  rw [domain_factor p _ _ _ _ (hw A A) (hi V A) (hv A),hs,h,add_sub_add_right_eq_sub]

theorem domain_nonscalar_rates [Fintype ι] (hr : 1 < Fintype.card ι)
    {I : Type} [Fintype I] (d : I → ℝ) (hd : ∀ i, 0 < d i) (ht : ∑ i, d i = 1)
    (hne : ¬ ∀ i j, d i = d j)
    (α : FreeGroup ι →* (N ≃⋆ₐ[ℂ] N))
    (tu : ∀ g, Translates y (Equiv.mulLeft g) (α g))
    (hp : ∀ g a b, q.form (α g a) (α g b) = q.form a b)
    (he : ∀ A, let D := jointDensity q (y.ch A) (y.ch A)
      vonEntropy (marginalA D) = size A * spectralSum d ∧
      vonEntropy D = eigenEntropy d A ∧
      sInf (matrixTestValues q (y.ch A)) = -size A * spectralSum d + eigenEntropy d A) :
    matrixSiteEntropy q (y.ch ∅) = 0 ∧
    f (fun A => matrixSiteEntropy q (y.ch A)) ≠ ⊥ ∧
    f (fun A => sInf (matrixTestValues q (y.ch A))) = ⊥ := by
  classical
  have hk := pair_law (twoSite_submodular q y y)
    (fun g => twoSite_invariant q y y (Equiv.mulLeft g) (α g) (hp g) (tu g) (tu g))
  have hdiag : (fun U => pairEval (twoSiteEntropy q y y) U U) =
      fun U => eigenEntropy d U := funext fun U => (twoSite_eval q y y U U).trans (he U).2.1
  have law := hk.diagonal
  have ha := law.1
  rw [hdiag] at ha
  have hi (i : ι) (U : Finset (FreeGroup ι)) :
      eigenEntropy d (U.map (shift i).toEmbedding) = eigenEntropy d U := by
    rw [← congrFun hdiag,← congrFun hdiag]
    exact law.2 (FreeGroup.of i) U
  have hh : (fun U => matrixSiteEntropy q (y.ch U)) = fun U => size U * spectralSum d :=
    funext fun U => (he U).1
  have hc : (fun U => sInf (matrixTestValues q (y.ch U))) =
      fun U => -size U * spectralSum d + eigenEntropy d U := funext fun U => (he U).2.2
  refine ⟨(congrFun hh ∅).trans (by simp [size]),?_,?_⟩
  · rw [hh,bernoulli_f]
    exact EReal.coe_ne_bot _
  rw [hc,subtract_volume_rate _ ha hi,eigen_free_rate d hr.le hd ht ha hi,
    if_neg (not_or.mpr ⟨ne_of_gt hr,hne⟩),EReal.bot_add]
end
end Entropy
