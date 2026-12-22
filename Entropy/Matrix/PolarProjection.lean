import Entropy.Matrix.BoundedPolar

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

theorem real_proj_idem (K : ClosedSubmodule ℝ H) (x : H) :
    realProj K (realProj K x) = realProj K x :=
  Submodule.starProjection_eq_self_iff.mpr (K.toSubmodule.starProjection_apply_mem x)

theorem diff_proj (x : H) :
    tomitaDifference S (realProj S.toClosedSubmodule x) =
      tomitaDifference S x - realProj S.toClosedSubmodule.mulI (tomitaDifference S x) := by
  simp only [tomitaDifference,ContinuousLinearMap.sub_apply,map_sub,real_proj_idem]
  abel

theorem diff_proj_rotated (x : H) :
    tomitaDifference S (realProj S.toClosedSubmodule.mulI x) =
      tomitaDifference S x - realProj S.toClosedSubmodule (tomitaDifference S x) := by
  simp only [tomitaDifference,ContinuousLinearMap.sub_apply,map_sub,real_proj_idem]
  abel

theorem absolute_proj (x : H) :
    tomitaAbsolute S (realProj S.toClosedSubmodule x) =
      realProj S.toClosedSubmodule (tomitaAbsolute S x) := by
  apply real_commute_sqrt _ _ (tomita_square_nonneg S)
  intro v
  change tomitaDifference S (tomitaDifference S (realProj S.toClosedSubmodule v)) =
    realProj S.toClosedSubmodule (tomitaDifference S (tomitaDifference S v))
  rw [diff_proj,map_sub,diff_proj_rotated,sub_sub_cancel]

theorem absolute_proj_rotated (x : H) :
    tomitaAbsolute S (realProj S.toClosedSubmodule.mulI x) =
      realProj S.toClosedSubmodule.mulI (tomitaAbsolute S x) := by
  apply real_commute_sqrt _ _ (tomita_square_nonneg S)
  intro v
  change tomitaDifference S (tomitaDifference S (realProj S.toClosedSubmodule.mulI v)) =
    realProj S.toClosedSubmodule.mulI (tomitaDifference S (tomitaDifference S v))
  rw [diff_proj_rotated,map_sub,diff_proj,sub_sub_cancel]

def polarJ : H →ₗ⋆[ℂ] H := (bounded_polar S).choose

theorem polar_invol (x : H) : polarJ S (polarJ S x) = x :=
  (bounded_polar S).choose_spec.1 x

theorem polar_anti (x y : H) : ⟪polarJ S x,polarJ S y⟫_ℂ = ⟪y,x⟫_ℂ :=
  (bounded_polar S).choose_spec.2.1 x y

theorem polar_difference (x : H) : polarJ S (tomitaDifference S x) = tomitaAbsolute S x :=
  (bounded_polar S).choose_spec.2.2.2 x

theorem polar_proj (x : H) :
    polarJ S (realProj S.toClosedSubmodule x) =
      polarJ S x - realProj S.toClosedSubmodule.mulI (polarJ S x) := by
  have hc := anti_continuous _ (polar_anti S)
  refine (difference_dense S).induction_on (p := fun v =>
    polarJ S (realProj S.toClosedSubmodule v) =
      polarJ S v - realProj S.toClosedSubmodule.mulI (polarJ S v)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  have e := diff_proj_rotated S v
  rw [← sub_sub_cancel (tomitaDifference S v) (realProj S.toClosedSubmodule (tomitaDifference S v)),
    ← e,map_sub,polar_difference,polar_difference,absolute_proj_rotated]

theorem polar_sympl (x : H) : polarJ S x ∈ S.toClosedSubmodule.symplComp ↔
    x ∈ S.toClosedSubmodule := by
  let K := S.toClosedSubmodule
  have eq : polarJ S x ∈ K.symplComp ↔ realProj K.mulI (polarJ S x) = 0 := by
    change polarJ S x ∈ K.mulI.toSubmoduleᗮ ↔ _
    rw [← Submodule.ker_starProjection]
    rfl
  rw [eq]
  have h := polar_proj S x
  change polarJ S (realProj K x) = polarJ S x - realProj K.mulI (polarJ S x) at h
  constructor
  · intro hz
    rw [hz,sub_zero] at h
    have he := congrArg (polarJ S) h
    rw [polar_invol,polar_invol] at he
    exact Submodule.starProjection_eq_self_iff.mp he
  intro hx
  have he : realProj K x = x := Submodule.starProjection_eq_self_iff.mpr hx
  rw [he] at h
  exact sub_eq_self.mp h.symm

end
end Entropy
