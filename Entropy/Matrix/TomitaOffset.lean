import Entropy.Matrix.DualPolar

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

def tomitaOffset : H →L[ℂ] H := tomitaSum S - 1
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S
local notation "C" => tomitaDifference S

theorem offset_symmetric (x y : H) : ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ := by
  simp only [tomitaOffset,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    inner_sub_left,inner_sub_right,sum_proj_symmetric]

theorem offset_selfadjoint : IsSelfAdjoint D :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (offset_symmetric S)

theorem offset_square (x : H) : F (F x) + D (D x) = x := by
  rw [absolute_square]
  let P := realProj S.toClosedSubmodule
  let Q := realProj S.toClosedSubmodule.mulI
  change (P (P x - Q x) - Q (P x - Q x)) +
    (P (P x + Q x - x) + Q (P x + Q x - x) - (P x + Q x - x)) = x
  dsimp only [P,Q]
  simp only [map_sub,map_add,real_proj_idem]
  abel

theorem offset_identity : F * F = 1 - D * D := by
  apply ContinuousLinearMap.ext
  intro x
  exact eq_sub_of_add_eq (offset_square S x)

theorem offset_commute : Commute F D := by
  apply ContinuousLinearMap.ext
  intro x
  change F (tomitaSum S x - x) = tomitaSum S (F x) - F x
  change F (realProj S.toClosedSubmodule x + realProj S.toClosedSubmodule.mulI x - x) =
    realProj S.toClosedSubmodule (F x) + realProj S.toClosedSubmodule.mulI (F x) - F x
  rw [map_sub,map_add,absolute_proj,absolute_proj_rotated]

theorem offset_norm_sq (x : H) : ‖F x‖^2 + ‖D x‖^2 = ‖x‖^2 := by
  have h := congrArg (fun y => ⟪y,x⟫_ℂ) (offset_square S x)
  dsimp only at h
  rw [inner_add_left,absolute_symmetric,offset_symmetric] at h
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact congrArg Complex.re h

theorem offset_contraction : ‖D‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  nlinarith [offset_norm_sq S x,sq_nonneg ‖F x‖,norm_nonneg x,norm_nonneg (D x)]

theorem absolute_dense : DenseRange F := by
  intro x
  rw [← polar_invol S x]
  refine (difference_dense S).induction_on (p := fun v => polarJ S v ∈ closure (Set.range F))
    (polarJ S x) (isClosed_closure.preimage (anti_continuous _ (polar_anti S))) ?_
  intro y
  exact subset_closure ⟨y,(polar_difference S y).symm⟩

theorem polar_absolute_commutes (x : H) : F (polarJ S x) = polarJ S (F x) := by
  have h := anti_continuous _ (polar_anti S)
  refine (difference_dense S).induction_on (p := fun v => F (polarJ S v) = polarJ S (F v))
    x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [absolute_commutes,polar_difference,polar_difference]

end
end Entropy
