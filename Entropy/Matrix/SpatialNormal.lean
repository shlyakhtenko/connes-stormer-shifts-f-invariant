import Entropy.Matrix.SpatialExtension
import Entropy.Matrix.LocalEigen
namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}

variable {G : Type} [Group G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))




variable (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ a, a ∈ M ↔ W.conjStarAlgEquiv a ∈ N)

def spatialEquiv : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra where
  toFun a := ⟨_,(hW a.val).mp a.property⟩
  invFun b := ⟨W.conjStarAlgEquiv.symm b.val,(hW _).mpr (by
    rw [StarAlgEquiv.apply_symm_apply]; exact b.property)⟩
  left_inv a := Subtype.ext (W.conjStarAlgEquiv.symm_apply_apply a.val)
  right_inv b := Subtype.ext (W.conjStarAlgEquiv.apply_symm_apply b.val)
  map_mul' a b := Subtype.ext (map_mul W.conjStarAlgEquiv a.val b.val)
  map_add' a b := Subtype.ext (map_add W.conjStarAlgEquiv a.val b.val)
  map_smul' c a := Subtype.ext (map_smul W.conjStarAlgEquiv c a.val)
  map_star' a := Subtype.ext (map_star W.conjStarAlgEquiv a.val)

attribute [local instance] vpGroup vpSpace

theorem spatial_normal (x y : K) :
    ∃ w : vectorSpacePredual M, ∀ a : M.toStarSubalgebra,
      ⟪x,(spatialEquiv W hW a).val y⟫_ℂ = (concretePredual M).symm a w := by
  obtain ⟨w,hw⟩ := concrete_normal M (W.symm x) (W.symm y)
  refine ⟨w,fun a => ?_⟩
  rw [← hw]
  change ⟪x,W (a.val (W.symm y))⟫_ℂ = ⟪W.symm x,a.val (W.symm y)⟫_ℂ
  exact (congrArg (fun z => ⟪z,W (a.val (W.symm y))⟫_ℂ)
    (W.apply_symm_apply x).symm).trans (W.inner_map_map _ _)

theorem spatial_state (e : W ξ = η) (a : M.toStarSubalgebra) :
    vecForm η (spatialEquiv W hW a).val = vecForm ξ a.val := by
  subst η
  change ⟪W ξ,W (a.val (W.symm (W ξ)))⟫_ℂ = _
  rw [W.symm_apply_apply]
  exact W.inner_map_map _ _

end
end Entropy
