import Entropy.Matrix.GeneratorChart

namespace Entropy
open FreeGroup Finset
noncomputable section
variable {ι : Type} [DecidableEq ι]
  {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {e : StrongDual ℂ X ≃ₗᵢ[ℂ] M} {α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)}
  {T T' : AlgebraData} {S : TensorSystem (FreeGroup ι) T}
  {S' : TensorSystem (FreeGroup ι) T'} {φ : Channel T M} {ψ : Channel T' M}

variable (s : ModularModel M H)
    (u : GeneratorChart S φ α) (v : GeneratorChart S' ψ α)

theorem chart_pairing_limits
    (normal : ∀ x y : H, ∃ w : X, ∀ a : M, inner ℂ x (s.act a y) = e.symm a w)
    (hi : ∀ g a b, (modularPair s).form (α g a) (α g b) = (modularPair s).form a b)
    (hg : Generating e S α φ) (hg' : Generating e S' α ψ) :
    let p := modularPair s
    let L := twoSiteEntropy p u.family v.family
    Submodular L ∧ (∀ g U, L (U.map (simultaneous g).toEmbedding) = L U) ∧
    Conditional (fun B A => pairEval L A B)
      (fun A => sInf (matrixTestValues p (u.family.ch A))) ∧
    Conditional (pairEval L) (fun B => sInf (matrixTestValues p (v.family.ch B))) := by
  intro p L
  have hn := modular_normal s e normal
  have hs := modular_symmetry s
  refine ⟨twoSite_submodular p u.family v.family,
    fun g => twoSite_invariant p u.family v.family (Equiv.mulLeft g) (α g)
      (hi g) (u.translate g) (v.translate g),?_,?_⟩
  · intro A
    refine one_sided_limit p e α S' v.retract ψ hs hn hg' (u.family.ch A)
      (pairEval L A) (pairEval L ∅) ?_ ?_
    · intro B
      rw [← v.restrict]
      exact twoSite_eval p u.family v.family A B
    · intro B
      rw [← v.restrict]
      exact twoSite_second p u.family v.family hs B
  · intro B
    refine one_sided_limit p e α S u.retract φ hs hn hg (v.family.ch B)
      (fun A => pairEval L A B) (fun A => pairEval L A ∅) ?_ ?_
    · intro A
      rw [← u.restrict]
      exact (twoSite_eval p u.family v.family A B).trans (joint_entropy_exchange p hs _ _)
    · intro A
      rw [← u.restrict]
      exact twoSite_first p u.family v.family A

end
end Entropy
