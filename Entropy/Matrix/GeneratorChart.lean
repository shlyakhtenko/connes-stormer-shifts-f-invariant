import Entropy.Matrix.RegularTrace
import Entropy.Matrix.SumIndependence

namespace Entropy
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {e : StrongDual ℂ X ≃ₗᵢ[ℂ] M} {α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)}
  {T T' : AlgebraData} {S : TensorSystem (FreeGroup ι) T}
  {S' : TensorSystem (FreeGroup ι) T'} {φ : Channel T M} {ψ : Channel T' M}

structure GeneratorChart (S : TensorSystem (FreeGroup ι) T) (φ : Channel T M)
    (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) where
  index : Finset (FreeGroup ι) → Type
  [finite : ∀ U, Fintype (index U)]
  [dec : ∀ U, DecidableEq (index U)]
  [inhabited : ∀ U, Nonempty (index U)]
  [empty : Subsingleton (index ∅)]
  retract : ∀ U, MatrixRetract (S.block U).toAlgebraData (index U)
  family : ChannelFamily M index
  restrict : ∀ U, family.ch U = projectedRestriction S retract φ U
  translate : ∀ g, Translates family (Equiv.mulLeft g) (α g)

attribute [instance] GeneratorChart.finite GeneratorChart.dec GeneratorChart.inhabited GeneratorChart.empty

omit [CompleteSpace X] [Fintype ι] in
theorem generator_chart_exists [Nontrivial M] (hg : Generating e S α φ) :
    Nonempty (GeneratorChart S φ α) := by
  obtain ⟨n,d,hd,⟨j⟩⟩ := finite_block_coordinates S.base
  letI : Nonempty (Fin n) := by
    by_contra h
    have hzero : (0 : S.base) = 1 := by
      apply j.symm.injective
      funext i
      exact (h ⟨i⟩).elim
    have he := congrArg (S.site 1) hzero
    rw [map_zero,map_one] at he
    have hf := congrArg φ he
    rw [map_zero,φ.unital] at hf
    exact zero_ne_one hf
  letI (i : Fin n) : NeZero (d i) := hd i
  letI (i : Fin n) : Nonempty (Fin (d i)) := inferInstance
  let I := Σ i, Fin (d i)
  letI : Nonempty I := ⟨⟨Classical.arbitrary _,Classical.arbitrary _⟩⟩
  letI : Subsingleton (Config (∅ : Finset (FreeGroup ι)) I) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  obtain ⟨r,u,hr,ht⟩ := sum_chart (fun i => Fin (d i)) S j φ α hg.2.1
  exact ⟨⟨fun U => Config U I,r,u,hr,ht⟩⟩

local notation "D" => Finset (FreeGroup ι)

theorem chart_independence (s : ModularModel M H)
    (u : GeneratorChart S φ α) (v : GeneratorChart S' ψ α)
    (normal : ∀ x y : H, ∃ w : X, ∀ a : M, inner ℂ x (s.act a y) = e.symm a w)
    (impl : ∀ g, ∃ U : H →ₗ[ℂ] H, (∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) ∧
      U s.ξ = s.ξ ∧ (∀ x, U (s.J x) = s.J (U x)) ∧
      ∀ a x, U (s.act a x) = s.act (α g a) (U x))
    (hg : Generating e S α φ) (hg' : Generating e S' α ψ) :
    let a : D → ℝ := fun A => matrixSiteEntropy (modularPair s) (projectedRestriction S u.retract φ A);
    let b : D → ℝ := fun B => matrixSiteEntropy (modularPair s) (projectedRestriction S' v.retract ψ B);
    let c : D → ℝ := fun A => sInf (matrixTestValues (modularPair s) (projectedRestriction S u.retract φ A));
    let d : D → ℝ := fun B => sInf (matrixTestValues (modularPair s) (projectedRestriction S' v.retract ψ B));
    (Entropy.f (ι := ι) a ≠ (⊥ : EReal) ∨ f c ≠ (⊥ : EReal)) → (Entropy.f (ι := ι) b ≠ (⊥ : EReal) ∨ f d ≠ (⊥ : EReal)) → ∀ b₁ b₂ : FBasis ι,
    basisInf (basisShift b₁) 1 a - basisInf (basisShift b₁) 1 c =
    basisInf (basisShift b₂) 1 b - basisInf (basisShift b₂) 1 d := by
  exact modular_independence e α S S' u.retract v.retract φ ψ s u.family v.family
    u.restrict v.restrict u.translate v.translate normal impl hg hg'

omit [CompleteSpace X] [Fintype ι] in
theorem modular_generator_chart (s : ModularModel M H) (hg : Generating e S α φ) :
    Nonempty (GeneratorChart S φ α) := by
  letI : Nontrivial M := ⟨⟨0,1,fun h => by
    have hh := (modularPair s).unit
    rw [← h,map_zero] at hh
    exact zero_ne_one hh⟩⟩
  exact generator_chart_exists hg

end
end Entropy
