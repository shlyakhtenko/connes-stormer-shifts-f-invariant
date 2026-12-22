import Entropy.Matrix.DifferenceLift
import Entropy.Matrix.TomitaSum

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

variable (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)


theorem difference_star_extend (N : VonNeumannAlgebra H) (T : H →L[ℂ] H)
    (h : ∀ y : selfAdjoint N.toStarSubalgebra,
      tomitaDifference (orbitStandard M ξ hc hs) (y.val.val ξ) = T (y.val.val ξ))
    {a : H →L[ℂ] H} (ha : a ∈ N) :
    tomitaDifference (orbitStandard M ξ hc hs) (a ξ) = T (star a ξ) := by
  let z : N.toStarSubalgebra := ⟨a,ha⟩
  let x := realPart z
  let y := imaginaryPart z
  have e : x.val.val + Complex.I • y.val.val = a :=
    congrArg Subtype.val (realPart_add_I_smul_imaginaryPart z)
  have hx : star x.val.val = x.val.val := congrArg Subtype.val x.property.star_eq
  have hy : star y.val.val = y.val.val := congrArg Subtype.val y.property.star_eq
  rw [← e,star_add,star_smul,hx,hy,Complex.star_def,Complex.conj_I,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_add,map_add,
    tomita_difference_I,map_smul,h x,h y]

theorem diff_on_algebra {a : H →L[ℂ] H} (ha : a ∈ M) :
    tomitaDifference (orbitStandard M ξ hc hs) (a ξ) =
      tomitaComplement (orbitStandard M ξ hc hs) (star a ξ) :=
  difference_star_extend M ξ hc hs M _ (fun y => diff_on_real _ (real_orbit_mem M ξ y)) ha

theorem diff_on_commutant {a : H →L[ℂ] H} (ha : a ∈ M.commutant) :
    tomitaDifference (orbitStandard M ξ hc hs) (a ξ) =
      tomitaSum (orbitStandard M ξ hc hs) (star a ξ) :=
  difference_star_extend M ξ hc hs M.commutant _ (fun y => diff_on_sympl _
    (mem_symplComp_iff.mpr fun _ hx => real_orbit_im M ξ hx y)) ha

end
end Entropy
