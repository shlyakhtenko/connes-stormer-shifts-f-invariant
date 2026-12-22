import Entropy.Matrix.OrbitLeft
import Entropy.Matrix.MirrorMASA

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem directed_vector_approx {J : Type} [Nonempty J] [SemilatticeSup J]
    (B : J → VonNeumannAlgebra H) (hm : Monotone B) (v : H)
    {x : H →L[ℂ] H} (hx : x ∈ sSup (Set.range B)) (ε : ℝ) (he : 0 < ε) :
    ∃ j, ∃ a ∈ B j, ‖(x-a) v‖ < ε := by
  let D : Submodule ℂ H := {
    carrier := {w | ∃ j, ∃ a ∈ B j, a v = w}
    zero_mem' := ⟨Classical.arbitrary J,0,(B _).zero_mem,rfl⟩
    add_mem' := by
      rintro _ _ ⟨i,a,ha,rfl⟩ ⟨j,b,hb,rfl⟩
      exact ⟨i ⊔ j,a+b,(B _).add_mem (hm le_sup_left ha) (hm le_sup_right hb),rfl⟩
    smul_mem' := by
      rintro c _ ⟨i,a,ha,rfl⟩
      exact ⟨i,c • a,(B i).toStarSubalgebra.smul_mem ha c,rfl⟩ }
  let E := D.topologicalClosure
  letI : CompleteSpace E := Submodule.isClosed_topologicalClosure D |>.completeSpace_coe
  let P := E.starProjection
  let C : VonNeumannAlgebra H := {
    toStarSubalgebra := StarSubalgebra.centralizer ℂ {P}
    centralizer_centralizer' := by simp }
  have hi (i) (a : H →L[ℂ] H) (ha : a ∈ B i) :
      Set.MapsTo a (E : Set H) (E : Set H) := by
    apply Set.MapsTo.closure _ a.continuous
    rintro _ ⟨j,b,hb,rfl⟩
    exact ⟨i ⊔ j,a*b,(B _).mul_mem (hm le_sup_left ha) (hm le_sup_right hb),rfl⟩
  have hle : sSup (Set.range B) ≤ C := by
    apply sSup_le
    rintro _ ⟨i,rfl⟩ a ha
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ rfl
    have h : P*a = a*P := by
      ext w
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · exact hi _ _ ha (Submodule.starProjection_apply_mem _ _)
      intro z hz
      change ⟪a w - a (P w),z⟫_ℂ = 0
      rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
      exact Submodule.starProjection_inner_eq_zero _ _ (hi _ _ ((B i).toStarSubalgebra.star_mem' ha) hz)
    exact ⟨h,by rw [show star P = P from (isSelfAdjoint_starProjection E).star_eq]; exact h⟩
  have hv : P v = v := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure D ⟨Classical.arbitrary J,1,(B _).one_mem,rfl⟩)
  have h : x v ∈ E := by
    have k := ((StarSubalgebra.mem_centralizer_iff ℂ (s := {P})).mp (hle hx) P rfl).1
    apply Submodule.starProjection_eq_self_iff.mp
    change P (x v) = x v
    rw [← ContinuousLinearMap.mul_apply,k,ContinuousLinearMap.mul_apply,hv]
  obtain ⟨_,⟨j,a,ha,rfl⟩,hk⟩ := Metric.mem_closure_iff.mp (show x v ∈ closure (D : Set H) from h) ε he
  rw [dist_eq_norm] at hk
  exact ⟨j,a,ha,hk⟩

end
end Entropy
