import Entropy.Matrix.StrongPair
import Entropy.Matrix.RelativeJoin

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem vector_closed_subalgebra (D : StarSubalgebra ℂ M.toStarSubalgebra)
    (hd : ∀ a : M.toStarSubalgebra, a.val ξ ∈ closure (Set.range
      (fun b : D => b.val.val ξ)) → a ∈ D) :
    ∃ B : VonNeumannAlgebra H, B ≤ M ∧ ∀ a : M.toStarSubalgebra, a.val ∈ B ↔ a ∈ D := by
  let L : D →ₗ[ℂ] H := {
    toFun := fun a => a.val.val ξ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let E := L.range.topologicalClosure
  letI : CompleteSpace E := by unfold E; infer_instance
  let P := E.starProjection
  let C : VonNeumannAlgebra H := {
    toStarSubalgebra := StarSubalgebra.centralizer ℂ {P}
    centralizer_centralizer' := by simp }
  have hξ : P ξ = ξ := by
    apply Submodule.starProjection_eq_self_iff.mpr
    exact Submodule.le_topologicalClosure _ ⟨1,rfl⟩
  have hi (a : M.toStarSubalgebra) (ha : a ∈ D) :
      Set.MapsTo a.val (E : Set H) (E : Set H) := by
    apply Set.MapsTo.closure _ a.val.continuous
    rintro _ ⟨b,rfl⟩
    exact ⟨(⟨a,ha⟩ : D)*b,rfl⟩
  refine ⟨M ⊓ C,inf_le_left,fun a => ⟨fun h => hd a ?_,fun h => vn_inf_mem a.property ?_⟩⟩
  · have hm := (show M ⊓ C ≤ C from inf_le_right) h
    change a.val ∈ StarSubalgebra.centralizer ℂ {P} at hm
    rw [StarSubalgebra.mem_centralizer_iff] at hm
    have he := (hm P (Set.mem_singleton _)).1
    change a.val ξ ∈ E
    apply Submodule.starProjection_eq_self_iff.mp
    change P (a.val ξ) = a.val ξ
    rw [← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.mul_apply,hξ]
  change a.val ∈ StarSubalgebra.centralizer ℂ {P}
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ rfl
  have he : P*a.val = a.val*P := by
    ext w
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hi a h (Submodule.starProjection_apply_mem _ _)
    intro z hz
    change ⟪a.val w - a.val (P w),z⟫_ℂ = 0
    rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.starProjection_inner_eq_zero _ _ (hi _ (D.star_mem' h) hz)
  exact ⟨he,by rw [show star P = P from (isSelfAdjoint_starProjection E).star_eq]; exact he⟩

end
end Entropy
