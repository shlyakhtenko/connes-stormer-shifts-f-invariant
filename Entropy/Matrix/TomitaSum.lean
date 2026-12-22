import Entropy.Matrix.PolarFixed

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

def sumProj : H →L[ℝ] H :=
  realProj S.toClosedSubmodule + realProj S.toClosedSubmodule.mulI

theorem sum_proj_I (x : H) : sumProj S (I • x) = I • sumProj S x := by
  have h := proj_rotate S.toClosedSubmodule.mulI x
  rw [mulI_mulI_eq] at h
  rw [sumProj,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    proj_rotate,h,smul_add,add_comm]

def tomitaSum : H →L[ℂ] H where
  toFun := sumProj S
  map_add' := map_add _
  map_smul' c x := by
    have h : c • x = c.re • x + c.im • (I • x) := by
      rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,re_add_im]
    rw [h,map_add,map_smul,map_smul,sum_proj_I,
      ← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,re_add_im]
    rfl
  cont := (sumProj S).continuous

def tomitaComplement : H →L[ℂ] H := 1 + 1 - tomitaSum S

theorem sum_proj_symmetric (x y : H) :
    ⟪tomitaSum S x,y⟫_ℂ = ⟪x,tomitaSum S y⟫_ℂ := by
  have h (w : H) : (⟪tomitaSum S w,y⟫_ℂ).re = (⟪w,tomitaSum S y⟫_ℂ).re := by
    change ⟪sumProj S w,y⟫_ℝ = ⟪w,sumProj S y⟫_ℝ
    simp only [sumProj,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,
      Submodule.inner_starProjection_left_eq_right,realProj]
  apply Complex.ext (h x)
  simpa [inner_smul_left] using h (I • x)

theorem complement_symmetric (x y : H) :
    ⟪tomitaComplement S x,y⟫_ℂ = ⟪x,tomitaComplement S y⟫_ℂ := by
  simp only [tomitaComplement,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,inner_sub_left,inner_sub_right,inner_add_left,
    inner_add_right,sum_proj_symmetric]

theorem diff_on_real {x : H} (hx : x ∈ S.toClosedSubmodule) :
    tomitaDifference S x = tomitaComplement S x := by
  have he : realProj S.toClosedSubmodule x = x := Submodule.starProjection_eq_self_iff.mpr hx
  change realProj S.toClosedSubmodule x - realProj S.toClosedSubmodule.mulI x =
    x+x-(realProj S.toClosedSubmodule x + realProj S.toClosedSubmodule.mulI x)
  rw [he]
  abel

theorem diff_on_sympl {x : H} (hx : x ∈ S.toClosedSubmodule.symplComp) :
    tomitaDifference S x = tomitaSum S x := by
  have he : realProj S.toClosedSubmodule.mulI x = 0 := by
    change x ∈ S.toClosedSubmodule.mulI.toSubmoduleᗮ at hx
    rwa [← Submodule.ker_starProjection] at hx
  change realProj S.toClosedSubmodule x - realProj S.toClosedSubmodule.mulI x =
    realProj S.toClosedSubmodule x + realProj S.toClosedSubmodule.mulI x
  rw [he,sub_zero,add_zero]

end
end Entropy
