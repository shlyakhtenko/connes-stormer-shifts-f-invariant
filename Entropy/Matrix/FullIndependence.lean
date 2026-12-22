import Entropy.Matrix.FullCoordinates
import Entropy.Matrix.Compatible

namespace Entropy
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]
local notation "D" => Finset (FreeGroup ι)

variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {e : StrongDual ℂ X ≃ₗᵢ[ℂ] M} {α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)}
  {T T' : AlgebraData} [Nontrivial T] [Nontrivial T']
  {S : TensorSystem (FreeGroup ι) T} {S' : TensorSystem (FreeGroup ι) T'}
  {φ : Channel T M} {ψ : Channel T' M}
  {F F' : Type} [Fintype F] [DecidableEq F] [Nonempty F]
  [Fintype F'] [DecidableEq F'] [Nonempty F']
  (j : Matrix F F ℂ ≃⋆ₐ[ℂ] S.base) (k : Matrix F' F' ℂ ≃⋆ₐ[ℂ] S'.base)

def fullRestrictions (hg : Generating e S α φ) (A : D) :
    Channel (fullMatrix (Config A F)) M :=
  projectedRestriction S (full_chart S j φ α hg.2.1).choose φ A

theorem full_matrix_independence (s : ModularModel M H)
    (normal : ∀ x y : H, ∃ w : X, ∀ a : M, inner ℂ x (s.act a y) = e.symm a w)
    (impl : ∀ g, ∃ U : H →ₗ[ℂ] H, (∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) ∧
      U s.ξ = s.ξ ∧ (∀ x, U (s.J x) = s.J (U x)) ∧
      ∀ a x, U (s.act a x) = s.act (α g a) (U x))
    (hg : Generating e S α φ) (hg' : Generating e S' α ψ) :
    let a : D → ℝ := fun A => matrixSiteEntropy (modularPair s) (fullRestrictions j hg A);
    let b : D → ℝ := fun B => matrixSiteEntropy (modularPair s) (fullRestrictions k hg' B);
    let c : D → ℝ := fun A => sInf (matrixTestValues (modularPair s) (fullRestrictions j hg A));
    let d : D → ℝ := fun B => sInf (matrixTestValues (modularPair s) (fullRestrictions k hg' B));
    (Entropy.f (ι := ι) a ≠ (⊥ : EReal) ∨ f c ≠ (⊥ : EReal)) → (Entropy.f (ι := ι) b ≠ (⊥ : EReal) ∨ f d ≠ (⊥ : EReal)) → ∀ b₁ b₂ : FBasis ι,
    basisInf (basisShift b₁) 1 a - basisInf (basisShift b₁) 1 c =
    basisInf (basisShift b₂) 1 b - basisInf (basisShift b₂) 1 d := by
  obtain ⟨u,hu,tu⟩ := (full_chart S j φ α hg.2.1).choose_spec
  obtain ⟨v,hv,tv⟩ := (full_chart S' k ψ α hg'.2.1).choose_spec
  letI : Subsingleton (Config (∅ : D) F) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  letI : Subsingleton (Config (∅ : D) F') :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  exact modular_independence e α S S' (full_chart S j φ α hg.2.1).choose
    (full_chart S' k ψ α hg'.2.1).choose φ ψ s u v hu hv tu tv normal impl hg hg'

end
end Entropy
