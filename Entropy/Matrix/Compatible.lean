import Entropy.Matrix.Independence
import Entropy.Matrix.TwoSite
import Entropy.Matrix.Modular

namespace Entropy
open FreeGroup Finset
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]
local notation "G" => FreeGroup ι
local notation "D" => Finset (FreeGroup ι)

variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
  {T T' : AlgebraData} (S : TensorSystem (FreeGroup ι) T) (S' : TensorSystem (FreeGroup ι) T')
  {δ δ' : Finset (FreeGroup ι) → Type} [∀ U, Fintype (δ U)] [∀ U, DecidableEq (δ U)] [∀ U, Nonempty (δ U)]
  [∀ U, Fintype (δ' U)] [∀ U, DecidableEq (δ' U)] [∀ U, Nonempty (δ' U)]
  (r : ∀ U, MatrixRetract (S.block U).toAlgebraData (δ U))
  (r' : ∀ U, MatrixRetract (S'.block U).toAlgebraData (δ' U))
  (φ : Channel T M) (ψ : Channel T' M)


variable [Subsingleton (δ ∅)] [Subsingleton (δ' ∅)]

theorem compatible_independence
    (u : ChannelFamily M δ) (v : ChannelFamily M δ')
    (hu : ∀ A, u.ch A = projectedRestriction S r φ A)
    (hv : ∀ A, v.ch A = projectedRestriction S' r' ψ A)
    (tu : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (tv : ∀ g, Translates v (Equiv.mulLeft g) (α g))
    (hp : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
    (symm : ∀ a b, p.form a b = p.form b a)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, p.form a b = e.symm b x)
    (hg : Generating e S α φ) (hg' : Generating e S' α ψ) :
    let a : D → ℝ := fun A => matrixSiteEntropy p (projectedRestriction S r φ A);
    let b : D → ℝ := fun B => matrixSiteEntropy p (projectedRestriction S' r' ψ B);
    let c : D → ℝ := fun A => sInf (matrixTestValues p (projectedRestriction S r φ A));
    let d : D → ℝ := fun B => sInf (matrixTestValues p (projectedRestriction S' r' ψ B));
    (Entropy.f (ι := ι) a ≠ (⊥ : EReal) ∨ f c ≠ (⊥ : EReal)) → (Entropy.f (ι := ι) b ≠ (⊥ : EReal) ∨ f d ≠ (⊥ : EReal)) → ∀ b₁ b₂ : FBasis ι,
    basisInf (basisShift b₁) 1 a - basisInf (basisShift b₁) 1 c =
    basisInf (basisShift b₂) 1 b - basisInf (basisShift b₂) 1 d := by
  refine paired_channel_independence p e α S S' r r' φ ψ symm hn hg hg'
    (L := twoSiteEntropy p u v) (twoSite_submodular p u v)
    (fun g => twoSite_invariant p u v (Equiv.mulLeft g) (α g) (hp g) (tu g) (tv g))
    ?_ ?_ ?_
  · intro A B
    rw [← hu,← hv]
    exact twoSite_eval p u v A B
  · intro A
    rw [← hu]
    exact twoSite_first p u v A
  · intro B
    rw [← hv]
    exact twoSite_second p u v symm B

theorem modular_independence (s : ModularModel M H)
    (u : ChannelFamily M δ) (v : ChannelFamily M δ')
    (hu : ∀ A, u.ch A = projectedRestriction S r φ A)
    (hv : ∀ A, v.ch A = projectedRestriction S' r' ψ A)
    (tu : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (tv : ∀ g, Translates v (Equiv.mulLeft g) (α g))
    (normal : ∀ x y : H, ∃ w : X, ∀ a : M, inner ℂ x (s.act a y) = e.symm a w)
    (impl : ∀ g, ∃ U : H →ₗ[ℂ] H, (∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) ∧
      U s.ξ = s.ξ ∧ (∀ x, U (s.J x) = s.J (U x)) ∧
      ∀ a x, U (s.act a x) = s.act (α g a) (U x))
    (hg : Generating e S α φ) (hg' : Generating e S' α ψ) :
    let a : D → ℝ := fun A => matrixSiteEntropy (modularPair s) (projectedRestriction S r φ A);
    let b : D → ℝ := fun B => matrixSiteEntropy (modularPair s) (projectedRestriction S' r' ψ B);
    let c : D → ℝ := fun A => sInf (matrixTestValues (modularPair s) (projectedRestriction S r φ A));
    let d : D → ℝ := fun B => sInf (matrixTestValues (modularPair s) (projectedRestriction S' r' ψ B));
    (Entropy.f (ι := ι) a ≠ (⊥ : EReal) ∨ f c ≠ (⊥ : EReal)) → (Entropy.f (ι := ι) b ≠ (⊥ : EReal) ∨ f d ≠ (⊥ : EReal)) → ∀ b₁ b₂ : FBasis ι,
    basisInf (basisShift b₁) 1 a - basisInf (basisShift b₁) 1 c =
    basisInf (basisShift b₂) 1 b - basisInf (basisShift b₂) 1 d := by
  refine compatible_independence (modularPair s) e α S S' r r' φ ψ u v hu hv tu tv ?_
    (modular_symmetry s) (modular_normal s e normal) hg hg'
  intro g
  obtain ⟨U,hi,hξ,hj,ha⟩ := impl g
  exact modular_transport s s (α g) U hi hξ hj ha

end
end Entropy
