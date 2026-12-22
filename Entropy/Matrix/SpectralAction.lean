import Entropy.Matrix.EigenRate
import Entropy.Matrix.ProductAction

open scoped Classical
namespace Entropy
variable {ι I : Type} [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I] [Nonempty I]
  {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (p : VectorPairing M H) (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
  {T : AlgebraData} (S : TensorSystem (FreeGroup ι) T)
  (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
  (φ : Channel T M)
  (u : ChannelFamily M (fun A : Finset (FreeGroup ι) => Config A I))

theorem spectral_action_value
    (hu : ∀ A, u.ch A = projectedRestriction S r φ A)
    (tu : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (hp : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
    (symm : ∀ a b, p.form a b = p.form b a)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, p.form a b = e.symm b x)
    (hg : Generating e S α φ)
    (q : I → ℝ) (hq : ∀ i, 0 < q i) (ht : ∑ i, q i = 1)
    (hr : 1 ≤ Fintype.card ι)
    (hd : ∀ A, let D := jointDensity p (u.ch A) (u.ch A)
      vonEntropy (marginalA D) = size A * spectralSum q ∧
      vonEntropy D = eigenEntropy q A ∧
      sInf (matrixTestValues p (u.ch A)) = -size A * spectralSum q + eigenEntropy q A) :
    actionValue p e α = some (if Fintype.card ι = 1 ∨ ∀ i j, q i = q j
      then ((2 * spectralSum q : ℝ) : EReal) else ⊤) := by
  letI : Subsingleton (Config (∅ : Finset (FreeGroup ι)) I) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  apply actionValue_eq _ _ _ hp symm hn
  refine ⟨T,S,φ,(fun A => Config A I),inferInstance,inferInstance,inferInstance,
    inferInstance,r,u,hg,hu,tu,?_⟩
  have hk := pair_law (twoSite_submodular p u u)
    (fun g => twoSite_invariant p u u (Equiv.mulLeft g) (α g) (hp g) (tu g) (tu g))
  have hdiag : (fun U => pairEval (twoSiteEntropy p u u) U U) =
      fun U => eigenEntropy q U := funext fun U => (twoSite_eval p u u U U).trans (hd U).2.1
  have law := hk.diagonal
  have ha := law.1
  rw [hdiag] at ha
  have hi (i : ι) (U : Finset (FreeGroup ι)) :
      eigenEntropy q (U.map (shift i).toEmbedding) = eigenEntropy q U := by
    rw [← congrFun hdiag,← congrFun hdiag]
    exact law.2 (FreeGroup.of i) U
  have hh : (fun U => matrixSiteEntropy p (u.ch U)) = fun U => size U * spectralSum q :=
    funext fun U => (hd U).1
  have hc : (fun U => sInf (matrixTestValues p (u.ch U))) =
      fun U => -size U * spectralSum q + eigenEntropy q U := funext fun U => (hd U).2.2
  rw [hh,hc,channelValue,bernoulli_f,if_pos (Or.inl (EReal.coe_ne_bot _)),
    subtract_volume_rate _ ha hi,eigen_free_rate q hr hq ht ha hi]
  split
  · rw [zero_add,← EReal.coe_sub]
    congr 2
    ring
  · rw [EReal.bot_add,EReal.sub_bot (EReal.coe_ne_bot _)]

end Entropy
