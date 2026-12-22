import Entropy.Matrix.WeightedInclusion
import Entropy.Matrix.ConjugationExtension

namespace Entropy
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {G I H : Type} [DecidableEq G] [DecidableEq I] [Fintype I] {T : AlgebraData}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (q : I → ℝ) (hq : ∀ i, q i ≠ 0) (s : SiteUnits G I T)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)

include hq hj in
theorem product_conjugation (hd : Dense (⋃ A, Set.range (j A)))
    (hc : DenseRange (fun x => π x ξ))
    (hp : ∀ A i k, ⟪ξ,π (j A (single i k 1)) ξ⟫_ℂ =
      if i = k then (blockWeight q i : ℂ)^2 else 0) :
    ∃ J : H →ₗ⋆[ℂ] H, J ξ = ξ ∧ (∀ x, J (J x) = x) ∧
      (∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ) ∧
      ∀ A X, J (π (j A X) ξ) = π (j A (weightedStar (blockWeight q) X)) ξ := by
  let rel := fun x y : H => ∃ A X, π (j A X) ξ = x ∧
    π (j A (weightedStar (blockWeight q) X)) ξ = y
  have hπ : Continuous π := by fun_prop
  have hd' : Dense {x | ∃ y, rel x y} := by
    intro x
    refine hc.induction_on x (p := fun v => v ∈ closure {u | ∃ y, rel u y}) isClosed_closure ?_
    intro a
    refine hd.denseRange_val.induction_on a
      (p := fun b => π b ξ ∈ closure {u | ∃ y, rel u y})
      (isClosed_closure.preimage (show Continuous (fun b => π b ξ) by fun_prop)) ?_
    rintro ⟨b,hb⟩
    obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hb
    exact subset_closure ⟨_,A,X,rfl,rfl⟩
  have hs : ∀ x y, rel x y → rel y x := by
    rintro _ _ ⟨A,X,rfl,rfl⟩
    exact ⟨A,_,rfl,by rw [weightedStar_invol _ (blockWeight_ne q hq)]⟩
  have hi : ∀ x y z w, rel x y → rel z w → ⟪y,w⟫_ℂ = ⟪z,x⟫_ℂ := by
    rintro _ _ _ _ ⟨A,X,rfl,rfl⟩ ⟨B,Y,rfl,rfl⟩
    obtain ⟨U,hu,hu'⟩ := enlarge_weighted q hq s j hj
      (show A ⊆ A ∪ B from Finset.subset_union_left) X
    obtain ⟨V,hv,hv'⟩ := enlarge_weighted q hq s j hj
      (show B ⊆ A ∪ B from Finset.subset_union_right) Y
    rw [← hu',← hv',← hu,← hv]
    exact weighted_inner _ (blockWeight_ne q hq) π (j _) ξ (hp _) U V
  obtain ⟨J,hJ,hinv,hanti⟩ := extend_conjugation rel hd' hs hi
  have he (A) (X) := hJ _ _ (show rel (π (j A X) ξ)
    (π (j A (weightedStar (blockWeight q) X)) ξ) from ⟨A,X,rfl,rfl⟩)
  refine ⟨J,?_,hinv,hanti,he⟩
  simpa [weightedStar_one _ (blockWeight_ne q hq)] using he ∅ 1

end
end Entropy
