import Entropy.Matrix.PolarProjection

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

theorem polar_fixed {x : H} (hx : x ∈ S.toClosedSubmodule)
    (hy : x ∈ S.toClosedSubmodule.symplComp) : polarJ S x = x := by
  have hp : realProj S.toClosedSubmodule x = x :=
    Submodule.starProjection_eq_self_iff.mpr hx
  have hq : realProj S.toClosedSubmodule.mulI x = 0 := by
    change x ∈ S.toClosedSubmodule.mulI.toSubmoduleᗮ at hy
    rwa [← Submodule.ker_starProjection] at hy
  have hd : tomitaDifference S x = x := by
    rw [tomitaDifference,ContinuousLinearMap.sub_apply,hp,hq,sub_zero]
  have h := polar_difference S x
  rw [hd] at h
  rw [h]
  let z := tomitaAbsolute S x - x
  have he : tomitaAbsolute S z = -z := by
    dsimp only [z]
    rw [map_sub,absolute_square,hd,hd,neg_sub]
  have hpos : 0 ≤ ⟪tomitaAbsolute S z,z⟫_ℝ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg (tomitaSquare S))).2 z
  rw [he,inner_neg_left] at hpos
  apply sub_eq_zero.mp
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (le_antisymm (neg_nonneg.mp hpos) real_inner_self_nonneg)

variable (M : VonNeumannAlgebra H) (ξ : H)
  (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)

theorem orbit_polar_fixed : polarJ (orbitStandard M ξ hc hs) ξ = ξ := by
  apply polar_fixed
  · exact real_orbit_mem M ξ ⟨1,show star (1 : M.toStarSubalgebra) = 1 by simp⟩
  apply mem_symplComp_iff.mpr
  intro x hx
  exact real_orbit_im M ξ hx ⟨1,show star (1 : M.commutant.toStarSubalgebra) = 1 by simp⟩

end
end Entropy
