import Entropy.Matrix.MirrorMASA
import Entropy.Matrix.InducedNormal
import Entropy.Matrix.ModuleVariationalCover
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
attribute [local instance] vpGroup vpSpace
set_option maxHeartbeats 1500000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (A : VonNeumannAlgebra H) (M : VonNeumannAlgebra K) (j : H →ₗᵢ[ℂ] K)

def moduleColumns (y : M.toStarSubalgebra) := y.val.comp j.toContinuousLinearMap

theorem module_induce_commutant
    (he : ∀ y ∈ M, ∃ x ∈ A, ∀ a b, ⟪j a,y (j b)⟫_ℂ = ⟪a,x b⟫_ℂ)
    (hd : DenseRange (inducedSum A.commutant (moduleColumns M j) 1)) :
    ∃ ρ : A.commutant.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K),
      Function.Injective ρ ∧ (∀ x, ρ x ∈ M.commutant) ∧
      (∀ x a, ρ x (j a) = j (x.val a)) ∧
      (∀ u v, ∃ w : vectorSpacePredual A.commutant, ∀ x,
        ⟪u,ρ x v⟫_ℂ = (concretePredual A.commutant).symm x w) ∧
      (∀ x y, y ∈ M.commutant → (∀ a, y (j a) = j (x.val a)) → y = ρ x) := by
  let W := moduleColumns M j
  have hc (u v : M.toStarSubalgebra) : (W u).adjoint.comp (W v) ∈ A.commutant.commutant := by
    obtain ⟨x,hx,heq⟩ := he _ (M.mul_mem (M.toStarSubalgebra.star_mem' u.property) v.property)
    have hh : (W u).adjoint.comp (W v) = x := by
      apply ContinuousLinearMap.ext
      intro b
      apply ext_inner_left ℂ
      intro a
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,← heq,
        ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      rfl
    rwa [commutant_commutant,hh]
  let ρ := inducedHom A.commutant W hc hd
  have hρ (x : A.commutant.toStarSubalgebra) (y : M.toStarSubalgebra) (a : H) :
      ρ x (y.val (j a)) = y.val (j (x.val a)) := induced_apply A.commutant W hc hd x y a
  have hj (x : A.commutant.toStarSubalgebra) (a : H) : ρ x (j a) = j (x.val a) := hρ x 1 a
  refine ⟨ρ,?_,?_,hj,induced_normal A.commutant W hc hd,?_⟩
  · intro x y h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro a
    apply j.injective
    rw [← hj,h,hj]
  · intro x
    apply mem_commutant_iff.mpr
    intro y hy
    apply induced_ext A.commutant W hd
    intro z a
    change y (ρ x (z.val (j a))) = ρ x ((y*z.val) (j a))
    rw [hρ]
    exact (hρ x ⟨_,M.mul_mem hy z.property⟩ a).symm
  intro x y hy h
  apply induced_ext A.commutant W hd
  intro z a
  change (y*z.val) (j a) = ρ x (z.val (j a))
  rw [hρ,← mem_commutant_iff.mp hy z.val z.property,ContinuousLinearMap.mul_apply,h]
end
end Entropy
