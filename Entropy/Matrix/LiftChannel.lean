import Entropy.Channel.Generating
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.CStarAlgebra.Hom

namespace Entropy
open scoped CStarAlgebra
noncomputable section

theorem faithful_nonneg {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Injective f) (a : A) (ha : 0 ≤ f a) : 0 ≤ a := by
  have hb : IsSelfAdjoint (f a) := IsSelfAdjoint.of_nonneg ha
  have hs : IsSelfAdjoint a := hf ((map_star f a).trans hb)
  apply (CFC.posPart_eq_self a).mp
  apply hf
  rw [CFC.posPart_def,f.map_cfcₙ (·⁺ : ℝ → ℝ) a (by fun_prop) (by simp) (by fun_prop) hs hb]
  exact (CFC.posPart_eq_self (f a)).mpr ha

variable {T M N : AlgebraData}

theorem lift_channel (f : M →⋆ₐ[ℂ] N) (hf : Function.Injective f)
    (u : Channel T N) (hu : ∀ x, ∃ y, f y = u x) :
    ∃ v : Channel T M, ∀ x, f (v x) = u x := by
  choose g hg using hu
  let L : T →ₗ[ℂ] M := {
    toFun := g
    map_add' := by intros; apply hf; simp [hg]
    map_smul' := by intros; apply hf; simp [hg] }
  have h1 : L 1 = 1 := hf ((hg 1).trans (u.unital.trans (map_one f).symm))
  refine ⟨⟨{ toLinearMap := L, map_cstarMatrix_nonneg' := ?_ },h1⟩,hg⟩
  intro n X hx
  let F : CStarMatrix (Fin n) (Fin n) M →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) N :=
    CStarMatrix.mapₙₐ (f : M →⋆ₙₐ[ℂ] N)
  have hi : Function.Injective F := by
    intro a b h
    apply CStarMatrix.ext
    intro i j
    exact hf (congrArg (fun Z : CStarMatrix (Fin n) (Fin n) N => Z i j) h)
  apply faithful_nonneg F hi
  have he : F (X.map L) = X.map u := by
    apply CStarMatrix.ext
    intro i j
    exact hg (X i j)
  rw [he]
  exact u.cp.map_cstarMatrix_nonneg' n X hx

end
end Entropy
