import Entropy.Matrix.Tests

namespace Entropy
noncomputable section
variable {ι : Type} [DecidableEq ι]
local notation "D" => Finset (FreeGroup ι)

variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {e : StrongDual ℂ X ≃ₗᵢ[ℂ] M} {α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)}
  {T T' : AlgebraData}
  {S : TensorSystem (FreeGroup ι) T} {S' : TensorSystem (FreeGroup ι) T'}
  {φ : Channel T M} {ψ : Channel T' M}
  {F F' : Type} [Fintype F] [DecidableEq F] [Nonempty F]
  [Fintype F'] [DecidableEq F'] [Nonempty F']
  {d : F → Type} {d' : F' → Type}
  [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
  [∀ a, Fintype (d' a)] [∀ a, DecidableEq (d' a)] [∀ a, Nonempty (d' a)]
  (j : (sumAlgebra d).carrier ≃⋆ₐ[ℂ] S.base) (k : (sumAlgebra d').carrier ≃⋆ₐ[ℂ] S'.base)

local instance limitIndexInhabited {β : Type} [Nonempty β] {t : β → Type}
    [∀ i, Nonempty (t i)] : Nonempty (Σ i, t i) :=
  ⟨⟨Classical.arbitrary β,Classical.arbitrary _⟩⟩

set_option maxHeartbeats 1600000 in
theorem direct_sum_limits (s : ModularModel M H)
    (normal : ∀ x y : H, ∃ w : X, ∀ a : M, inner ℂ x (s.act a y) = e.symm a w)
    (impl : ∀ g, ∃ U : H →ₗ[ℂ] H, (∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) ∧
      U s.ξ = s.ξ ∧ (∀ x, U (s.J x) = s.J (U x)) ∧
      ∀ a x, U (s.act a x) = s.act (α g a) (U x))
    (hg : Generating e S α φ) (hg' : Generating e S' α ψ) :
    ∃ L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ, Submodular L ∧
      (∀ g U, L (U.map (simultaneous g).toEmbedding) = L U) ∧
      (∀ A B, pairEval L A B = vonEntropy (jointDensity (modularPair s)
        (sumRestrictions j hg A) (sumRestrictions k hg' B))) ∧
      (∀ A, pairEval L A ∅ = matrixSiteEntropy (modularPair s) (sumRestrictions j hg A)) ∧
      (∀ B, pairEval L ∅ B = matrixSiteEntropy (modularPair s) (sumRestrictions k hg' B)) ∧
      Conditional (fun B A => pairEval L A B)
        (fun A => sInf (sumTestValues (modularPair s) (sumRestrictions j hg A))) ∧
      Conditional (pairEval L)
        (fun B => sInf (sumTestValues (modularPair s) (sumRestrictions k hg' B))) := by
  obtain ⟨u,hu,tu⟩ := (sum_chart d S j φ α hg.2.1).choose_spec
  obtain ⟨v,hv,tv⟩ := (sum_chart d' S' k ψ α hg'.2.1).choose_spec
  letI : Subsingleton (Config (∅ : D) (Σ a, d a)) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  letI : Subsingleton (Config (∅ : D) (Σ a, d' a)) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  let p := modularPair s
  let L := twoSiteEntropy p u v
  have symm := modular_symmetry s
  have hn := modular_normal s e normal
  have hj : ∀ A B, pairEval L A B = vonEntropy (jointDensity p
      (sumRestrictions j hg A) (sumRestrictions k hg' B)) := by
    intro A B
    unfold sumRestrictions
    rw [← hu,← hv]
    exact twoSite_eval p u v A B
  have h₁ : ∀ A, pairEval L A ∅ = matrixSiteEntropy p (sumRestrictions j hg A) := by
    intro A
    unfold sumRestrictions
    rw [← hu]
    exact twoSite_first p u v A
  have h₂ : ∀ B, pairEval L ∅ B = matrixSiteEntropy p (sumRestrictions k hg' B) := by
    intro B
    unfold sumRestrictions
    rw [← hv]
    exact twoSite_second p u v symm B
  refine ⟨L,twoSite_submodular p u v,?_,hj,h₁,h₂,?_,?_⟩
  · intro g
    obtain ⟨U,hi,hξ,hj',ha⟩ := impl g
    exact twoSite_invariant p u v (Equiv.mulLeft g) (α g)
      (modular_transport s s (α g) U hi hξ hj' ha) (tu g) (tv g)
  · simp only [sum_test_infimum]
    exact fun A => one_sided_limit p e α S' (sum_chart d' S' k ψ α hg'.2.1).choose ψ
      symm hn hg' (sumRestrictions j hg A) (pairEval L A) (pairEval L ∅) (hj A) h₂
  · simp only [sum_test_infimum]
    exact fun B => one_sided_limit p e α S (sum_chart d S j φ α hg.2.1).choose φ
      symm hn hg (sumRestrictions k hg' B) (fun A => pairEval L A B)
      (fun A => pairEval L A ∅) (fun A => (hj A B).trans (joint_entropy_exchange p symm _ _)) h₁

end
end Entropy
