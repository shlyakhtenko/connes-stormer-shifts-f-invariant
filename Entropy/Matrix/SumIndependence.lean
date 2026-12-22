import Entropy.Matrix.SumCoordinates
import Entropy.Matrix.Compatible

namespace Entropy
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]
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

local instance sumIndexInhabited {β : Type} [Nonempty β] {t : β → Type}
    [∀ i, Nonempty (t i)] : Nonempty (Σ i, t i) :=
  ⟨⟨Classical.arbitrary β,Classical.arbitrary _⟩⟩

def sumRestrictions (hg : Generating e S α φ) (A : D) :
    Channel (fullMatrix (Config A (Σ a, d a))) M :=
  projectedRestriction S (sum_chart d S j φ α hg.2.1).choose φ A

theorem direct_sum_independence (s : ModularModel M H)
    (normal : ∀ x y : H, ∃ w : X, ∀ a : M, inner ℂ x (s.act a y) = e.symm a w)
    (impl : ∀ g, ∃ U : H →ₗ[ℂ] H, (∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) ∧
      U s.ξ = s.ξ ∧ (∀ x, U (s.J x) = s.J (U x)) ∧
      ∀ a x, U (s.act a x) = s.act (α g a) (U x))
    (hg : Generating e S α φ) (hg' : Generating e S' α ψ) :
    let a : D → ℝ := fun A => matrixSiteEntropy (modularPair s) (sumRestrictions j hg A);
    let b : D → ℝ := fun B => matrixSiteEntropy (modularPair s) (sumRestrictions k hg' B);
    let c : D → ℝ := fun A => sInf (matrixTestValues (modularPair s) (sumRestrictions j hg A));
    let d : D → ℝ := fun B => sInf (matrixTestValues (modularPair s) (sumRestrictions k hg' B));
    (Entropy.f (ι := ι) a ≠ (⊥ : EReal) ∨ f c ≠ (⊥ : EReal)) → (Entropy.f (ι := ι) b ≠ (⊥ : EReal) ∨ f d ≠ (⊥ : EReal)) → ∀ b₁ b₂ : FBasis ι,
    basisInf (basisShift b₁) 1 a - basisInf (basisShift b₁) 1 c =
    basisInf (basisShift b₂) 1 b - basisInf (basisShift b₂) 1 d := by
  obtain ⟨u,hu,tu⟩ := (sum_chart d S j φ α hg.2.1).choose_spec
  obtain ⟨v,hv,tv⟩ := (sum_chart d' S' k ψ α hg'.2.1).choose_spec
  letI : Subsingleton (Config (∅ : D) (Σ a, d a)) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  letI : Subsingleton (Config (∅ : D) (Σ a, d' a)) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  exact modular_independence e α S S' (sum_chart d S j φ α hg.2.1).choose
    (sum_chart d' S' k ψ α hg'.2.1).choose φ ψ s u v hu hv tu tv normal impl hg hg'

end
end Entropy
