import Entropy.Matrix.NormalShift
import Entropy.Matrix.ConcretePredual

namespace Entropy
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H)

instance vnComplete : CompleteSpace N.toStarSubalgebra := by
  have hc : IsClosed (N : Set (H →L[ℂ] H)) := by
    rw [← N.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  exact hc.completeSpace_coe

instance vnCStar : CStarAlgebra N.toStarSubalgebra where

def vnData : AlgebraData where
  carrier := N.toStarSubalgebra
  order := CStarAlgebra.spectralOrder _
  starOrder := CStarAlgebra.spectralOrderedRing _

variable {G : Type} [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H))
  (hu : ∀ g a, a ∈ N ↔ (U g).conjStarAlgEquiv a ∈ N)

def vnShift (g : G) : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra where
  toFun a := ⟨_,(hu g a.val).mp a.property⟩
  invFun a := ⟨(U g).conjStarAlgEquiv.symm a.val,(hu g _).mpr (by
    rw [StarAlgEquiv.apply_symm_apply]; exact a.property)⟩
  left_inv a := Subtype.ext ((U g).conjStarAlgEquiv.symm_apply_apply a.val)
  right_inv a := Subtype.ext ((U g).conjStarAlgEquiv.apply_symm_apply a.val)
  map_mul' a b := Subtype.ext (map_mul (U g).conjStarAlgEquiv a.val b.val)
  map_add' a b := Subtype.ext (map_add (U g).conjStarAlgEquiv a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (U g).conjStarAlgEquiv c a.val)
  map_star' a := Subtype.ext (map_star (U g).conjStarAlgEquiv a.val)

def vnAction : G →* (N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) where
  toFun := vnShift N U hu
  map_one' := by
    apply StarAlgEquiv.ext
    intro a
    apply Subtype.ext
    change (U 1).conjStarAlgEquiv a.val = a.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply StarAlgEquiv.ext
    intro a
    apply Subtype.ext
    change (U (g*h)).conjStarAlgEquiv a.val =
      (U g).conjStarAlgEquiv ((U h).conjStarAlgEquiv a.val)
    rw [map_mul]
    rfl

attribute [local instance] vpGroup vpSpace

theorem vn_normal (x y : H) :
    ∃ w : vectorSpacePredual N, ∀ a : vnData N,
      ⟪x,N.toStarSubalgebra.subtype a y⟫_ℂ = (concretePredual N).symm a w :=
  concrete_normal N x y

end
end Entropy
