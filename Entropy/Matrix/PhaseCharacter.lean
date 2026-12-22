import Entropy.Matrix.ShiftSymmetry
import Entropy.Matrix.SpatialNormal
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

variable {G : Type} [CommGroup G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))




variable {J : Type} [Group J] (U : J →* (H ≃ₗᵢ[ℂ] H)) (V : J →* (K ≃ₗᵢ[ℂ] K))
    (W : H ≃ₗᵢ[ℂ] K) (c : J → G → Circle)

def phaseIntertwines (M : VonNeumannAlgebra H) (ξ : H) : Prop :=
  ∀ i g (x : H →L[ℂ] H), stateEigen M ξ (d g) x →
    (V i).conjStarAlgEquiv (W.conjStarAlgEquiv x) =
      (c i g : ℂ) • W.conjStarAlgEquiv ((U i).conjStarAlgEquiv x)

variable [Nontrivial H] (hu : ∀ g, eigenFrame M ξ (d g))
    (hc : phaseIntertwines d U V W c M ξ)

include hu hc in
theorem phase_character (i : J) (g h : G) : c i (g*h) = c i g*c i h := by
  obtain ⟨x,hx⟩ := frame_extend (hu g) (one_ne_zero : (1 : H →L[ℂ] H) ≠ 0)
  rw [one_mul] at hx
  obtain ⟨y,hy⟩ := frame_extend (hu h) hx
  have he := hc i (g*h) (x.val*y.val) (pairAt d g h x y).property
  rw [map_mul,map_mul,hc i g _ x.property,hc i h _ y.property,smul_mul_assoc,
    mul_smul_comm,smul_smul,← map_mul,← map_mul] at he
  have hn : W.conjStarAlgEquiv ((U i).conjStarAlgEquiv (x.val*y.val)) ≠ 0 := by
    intro e
    apply hy
    apply (U i).conjStarAlgEquiv.injective
    apply W.conjStarAlgEquiv.injective
    simpa only [map_zero] using e
  exact Subtype.ext (smul_left_injective ℂ hn he.symm)

include hu hc in
theorem phase_group (hU : ∀ i, U i ξ = ξ)
    (hm : ∀ i a, a ∈ M ↔ (U i).conjStarAlgEquiv a ∈ M)
    (i j : J) (g : G) : c (i*j) g = c i g*c j g := by
  obtain ⟨x,hx⟩ := frame_extend (hu g) (one_ne_zero : (1 : H →L[ℂ] H) ≠ 0)
  rw [one_mul] at hx
  have he := hc (i*j) g x.val x.property
  rw [map_mul U,map_mul V] at he
  change (V i).conjStarAlgEquiv ((V j).conjStarAlgEquiv (W.conjStarAlgEquiv x.val)) =
    (c (i*j) g : ℂ) • W.conjStarAlgEquiv ((U i).conjStarAlgEquiv ((U j).conjStarAlgEquiv x.val)) at he
  rw [hc j g _ x.property,map_smul,hc i g _ (eigen_covariant ξ _ _ (hU j) (hm j) x.property),
    smul_smul,mul_comm] at he
  have hn : W.conjStarAlgEquiv ((U i).conjStarAlgEquiv ((U j).conjStarAlgEquiv x.val)) ≠ 0 := by
    simpa using hx
  exact Subtype.ext (smul_left_injective ℂ hn he.symm)

include hu hc in
theorem phase_hom (hU : ∀ i, U i ξ = ξ)
    (hm : ∀ i a, a ∈ M ↔ (U i).conjStarAlgEquiv a ∈ M) :
    ∃ χ : J →* (G →* Circle), ∀ i g, χ i g = c i g := by
  let f := fun i => MonoidHom.mk' (c i) (phase_character d U V W c hu hc i)
  have e (i j) : f (i*j) = f i*f j := by
    apply MonoidHom.ext
    exact fun g => phase_group d U V W c hu hc hU hm i j g
  exact ⟨MonoidHom.mk' f e,fun _ _ => rfl⟩

end
end Entropy
