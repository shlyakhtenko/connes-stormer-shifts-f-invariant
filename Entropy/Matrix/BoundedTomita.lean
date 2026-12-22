import Entropy.Matrix.RealOrbit

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

def realProj (K : ClosedSubmodule ℝ H) : H →L[ℝ] H := K.toSubmodule.starProjection

def tomitaDifference : H →L[ℝ] H :=
  realProj S.toClosedSubmodule - realProj S.toClosedSubmodule.mulI

theorem tomita_difference_symmetric (x y : H) :
    ⟪tomitaDifference S x,y⟫_ℝ = ⟪x,tomitaDifference S y⟫_ℝ := by
  simp only [tomitaDifference,realProj,ContinuousLinearMap.sub_apply,inner_sub_left,
    inner_sub_right,Submodule.inner_starProjection_left_eq_right]

theorem tomita_difference_injective : Function.Injective (tomitaDifference S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let K := S.toClosedSubmodule
  change realProj K x - realProj K.mulI x = 0 at hx
  have he := sub_eq_zero.mp hx
  have hp : realProj K x ∈ K ⊓ K.mulI :=
    ⟨K.toSubmodule.starProjection_apply_mem x,he.symm ▸
      (K.mulI.toSubmodule.starProjection_apply_mem x : realProj K.mulI x ∈ K.mulI)⟩
  rw [show K ⊓ K.mulI = ⊥ from S.IsSeparating,ClosedSubmodule.mem_bot] at hp
  have h (L : ClosedSubmodule ℝ H) (hl : realProj L x = 0) : x ∈ Lᗮ := by
    have ht : x - realProj L x ∈ Lᗮ := L.toSubmodule.sub_starProjection_mem_orthogonal x
    rwa [hl,sub_zero] at ht
  have hz : x ∈ Kᗮ ⊓ K.mulIᗮ := ⟨h K hp,h K.mulI (he.symm.trans hp)⟩
  rwa [ClosedSubmodule.inf_orthogonal,show K ⊔ K.mulI = ⊤ from S.IsCyclic,
    ClosedSubmodule.top_orthogonal_eq_bot,ClosedSubmodule.mem_bot] at hz

theorem proj_rotate (K : ClosedSubmodule ℝ H) (x : H) :
    realProj K.mulI (I • x) = I • realProj K x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change I • realProj K x ∈ K.mulI
    rw [mem_mapEquiv_iff,scalarSMulCLE_symm_apply,Units.smul_def,Units.val_inv_eq_inv_val,
      val_UnitI,inv_smul_smul₀ I_ne_zero]
    exact K.toSubmodule.starProjection_apply_mem x
  intro w hw
  change w ∈ K.mulI at hw
  rw [mem_mapEquiv_iff,scalarSMulCLE_symm_apply,Units.smul_def,Units.val_inv_eq_inv_val,
    val_UnitI,inv_I] at hw
  have h : ⟪x - realProj K x,(-I) • w⟫_ℝ = 0 :=
    K.toSubmodule.starProjection_inner_eq_zero x _ hw
  rw [← smul_sub,inner_real_eq_re_inner,inner_smul_left,conj_I]
  rwa [inner_real_eq_re_inner,inner_smul_right] at h

theorem tomita_difference_I (x : H) :
    tomitaDifference S (I • x) = (-I) • tomitaDifference S x := by
  have h := proj_rotate S.toClosedSubmodule.mulI x
  rw [mulI_mulI_eq] at h
  rw [tomitaDifference,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    proj_rotate,h,neg_smul,smul_sub,neg_sub]

end
end Entropy
