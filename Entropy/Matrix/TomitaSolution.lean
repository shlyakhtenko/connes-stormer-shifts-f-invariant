import Entropy.Matrix.ProjectedSolution

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)

theorem projected_solution_scaled (r : ℂ) (hr : r.re = 1)
    (b : H →L[ℂ] H) (hb : b ∈ M.commutant) :
    ∃ a ∈ M, IsSelfAdjoint a ∧ ‖a‖ ≤ ‖b‖ ∧
      realProj (realOrbit M ξ) (r • a ξ) = realProj (realOrbit M ξ) (b ξ) := by
  by_cases h : b = 0
  · subst b
    exact ⟨0,M.zero_mem,by simp [IsSelfAdjoint],le_rfl,by simp⟩
  have hn := norm_pos_iff.mpr h
  have hu : ‖‖b‖⁻¹ • b‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  obtain ⟨a,ha,hs,h₁,he⟩ := projected_solution M ξ r hr _ (vn_real_smul M.commutant hb _) hu
  refine ⟨‖b‖ • a,vn_real_smul M ha _,
    IsSelfAdjoint.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint ‖b‖) hs,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn]
    exact mul_le_of_le_one_right hn.le h₁
  rw [ContinuousLinearMap.smul_apply,smul_comm r ‖b‖,map_smul _ ‖b‖,he,
    ← map_smul _ ‖b‖,ContinuousLinearMap.smul_apply,smul_inv_smul₀ hn.ne']

variable (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)

theorem selfadjoint_difference (b : selfAdjoint M.commutant.toStarSubalgebra) :
    ∃ a : selfAdjoint M.toStarSubalgebra, ‖a.val.val‖ ≤ ‖b.val.val‖ ∧
      tomitaDifference (orbitStandard M ξ hc hs) (b.val.val ξ) = a.val.val ξ := by
  obtain ⟨x,hx,hsa,hn,he⟩ := projected_solution_scaled M ξ 1 (by simp) _ b.val.property
  let a : selfAdjoint M.toStarSubalgebra :=
    ⟨⟨x,hx⟩,Subtype.ext hsa.star_eq⟩
  refine ⟨a,hn,?_⟩
  let K := realOrbit M ξ
  have hq : b.val.val ξ ∈ K.symplComp :=
    mem_symplComp_iff.mpr fun _ hv => real_orbit_im M ξ hv b
  change b.val.val ξ ∈ K.mulI.toSubmoduleᗮ at hq
  rw [← Submodule.ker_starProjection] at hq
  have hp : realProj K (x ξ) = x ξ :=
    Submodule.starProjection_eq_self_iff.mpr (real_orbit_mem M ξ a)
  rw [one_smul] at he
  change realProj K (b.val.val ξ) - realProj K.mulI (b.val.val ξ) = x ξ
  exact (congrArg₂ (· - ·) (he.symm.trans hp) (show realProj K.mulI (b.val.val ξ) = 0 from hq)).trans
    (sub_zero _)

end
end Entropy
