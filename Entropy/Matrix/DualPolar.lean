import Entropy.Matrix.SymplecticOrbit
import Entropy.Matrix.BoundedEquation

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

theorem real_proj_orthogonal (K : ClosedSubmodule ℝ H) :
    realProj Kᗮ = 1 - realProj K :=
  Submodule.starProjection_orthogonal' K.toSubmodule

theorem dual_difference : tomitaDifference S.symplComp = tomitaDifference S := by
  let K := S.toClosedSubmodule
  change realProj K.symplComp - realProj K.symplComp.mulI = realProj K - realProj K.mulI
  rw [mulI_symplComp,symplComp,symplComp,mulI_mulI_eq,real_proj_orthogonal,real_proj_orthogonal]
  abel

theorem dual_sum : tomitaSum S.symplComp = tomitaComplement S := by
  let K := S.toClosedSubmodule
  apply ContinuousLinearMap.ext
  intro x
  change realProj K.symplComp x + realProj K.symplComp.mulI x =
    x+x-(realProj K x + realProj K.mulI x)
  rw [mulI_symplComp,symplComp,symplComp,mulI_mulI_eq,real_proj_orthogonal,real_proj_orthogonal,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply]
  abel

theorem dual_polar (x : H) : polarJ S.symplComp x = polarJ S x := by
  have h : tomitaSquare S.symplComp = tomitaSquare S := by
    apply ContinuousLinearMap.ext
    intro y
    change tomitaDifference S.symplComp (tomitaDifference S.symplComp y) = _
    rw [dual_difference]
    rfl
  have ht := anti_continuous _ (polar_anti S.symplComp)
  have hs := anti_continuous _ (polar_anti S)
  refine (difference_dense S).induction_on (p := fun y => polarJ S.symplComp y = polarJ S y)
    x (isClosed_eq ht hs) ?_
  intro y
  have he := polar_difference S.symplComp y
  rw [dual_difference,tomitaAbsolute,h] at he
  rw [he,polar_difference]
  rfl

open VonNeumannAlgebra
variable (M : VonNeumannAlgebra H) (ξ : H)
  (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)

include hc in
theorem commutant_separating (a : H →L[ℂ] H) (ha : a ∈ M.commutant) (hz : a ξ = 0) :
    a = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  refine hc.induction_on (p := fun v => a v = 0) x
    (isClosed_eq a.continuous continuous_const) ?_
  intro b
  change (a*b.val) ξ = 0
  rw [← mem_commutant_iff.mp ha b.val b.property,ContinuousLinearMap.mul_apply,hz,map_zero]

theorem dual_standard :
    orbitStandard M.commutant ξ (separating_opposite_cyclic M ξ hs) (commutant_separating M ξ hc) =
      (orbitStandard M ξ hc hs).symplComp :=
  StandardSubspace.toClosedSubmodule_injective (commutant_orbit_eq M ξ hc)

end
end Entropy
