import Entropy.Channel.Value
import Entropy.Matrix.Power
import Entropy.Matrix.Rates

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

theorem product_action_value
    (hu : ∀ A, u.ch A = projectedRestriction S r φ A)
    (tu : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (hp : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
    (symm : ∀ a b, p.form a b = p.form b a)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, p.form a b = e.symm b x)
    (hg : Generating e S α φ) (ρ : Density (I × I))
    (hprod : ∀ A x y, (jointDensity p (u.ch A) (u.ch A)).matrix x y =
      ∏ i : A, ρ.matrix (x.1 i,x.2 i) (y.1 i,y.2 i)) :
    actionValue p e α = some ((2 * vonEntropy (marginalA ρ) - vonEntropy ρ : ℝ) : EReal) := by
  letI : Subsingleton (Config (∅ : Finset (FreeGroup ι)) I) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  apply actionValue_eq _ _ _ hp symm hn
  refine ⟨T,S,φ,(fun A => Config A I),inferInstance,inferInstance,inferInstance,
    inferInstance,r,u,hg,hu,tu,?_⟩
  have ha := fun A => joint_power_entropies ρ _ (hprod A)
  have hk := pair_law (twoSite_submodular p u u)
    (fun g => twoSite_invariant p u u (Equiv.mulLeft g) (α g) (hp g) (tu g) (tu g))
  refine bernoulli_value hk ?_ ?_ (fun A => (ha A).2.1) ?_
  · intro A
    exact (twoSite_second p u u symm A).trans (ha A).2.1
  · intro A
    exact (twoSite_eval p u u A A).trans (ha A).1
  · intro A
    apply one_sided_limit p e α S r φ symm hn hg (u.ch A)
      (pairEval (twoSiteEntropy p u u) A) (pairEval (twoSiteEntropy p u u) ∅)
    · intro B
      rw [← hu]
      exact twoSite_eval p u u A B
    · intro B
      rw [← hu]
      exact twoSite_second p u u symm B

end Entropy
