import Entropy.Matrix.TomitaSign
import Entropy.Matrix.DenseSupport
import Entropy.Matrix.RealBall

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

theorem projected_solution [Nontrivial H] (r : ℂ) (hr : r.re = 1)
    (b : H →L[ℂ] H) (hb : b ∈ M.commutant) (hn : ‖b‖ ≤ 1) :
    ∃ a ∈ M, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧
      realProj (realOrbit M ξ) (r • a ξ) = realProj (realOrbit M ξ) (b ξ) := by
  let K := realOrbit M ξ
  apply real_ball_cluster M ξ r
  refine dense_support K (Set.range (realOrbitMap M ξ)) _ rfl ?_ ?_
    (real_ball_convex M ξ r) (‖r‖ * ‖ξ‖) ?_ _ (K.toSubmodule.starProjection_apply_mem _) ?_
  · rintro _ ⟨a,_,_,_,rfl⟩
    exact K.toSubmodule.starProjection_apply_mem _
  · exact ⟨_,0,M.zero_mem,by simp [IsSelfAdjoint],by simp,rfl⟩
  · rintro _ ⟨a,_,_,ha,rfl⟩
    apply (K.toSubmodule.norm_starProjection_apply_le _).trans
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((a.le_opNorm ξ).trans
      (mul_le_of_le_one_left (norm_nonneg _) ha)) (norm_nonneg _)
  rintro _ ⟨y,rfl⟩
  obtain ⟨s,hm,hs,h₁,h₂⟩ := tomita_sign M ξ b hb hn y.val.val y.val.property
    (congrArg Subtype.val y.property.star_eq)
  refine ⟨_,⟨s,hm,hs,h₁,rfl⟩,?_⟩
  have h : K.toSubmodule.starProjection (realOrbitMap M ξ y) = realOrbitMap M ξ y :=
    Submodule.starProjection_eq_self_iff.mpr (real_orbit_mem M ξ y)
  change ⟪K.toSubmodule.starProjection (b ξ),realOrbitMap M ξ y⟫_ℝ ≤
    ⟪K.toSubmodule.starProjection (r • s ξ),realOrbitMap M ξ y⟫_ℝ
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.inner_starProjection_left_eq_right,h]
  exact h₂ r hr

end
end Entropy
