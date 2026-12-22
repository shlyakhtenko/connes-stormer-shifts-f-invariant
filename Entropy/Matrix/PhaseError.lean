import Entropy.Matrix.LiftTranslate
import Entropy.Matrix.PhaseSymmetry
import Entropy.Matrix.EigenBound

namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}

variable {G : Type} [CommGroup G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))
  {a : G → G → ℂ} (ha : ∀ g h, ‖a g h‖ = 1) (hm : liftMultiplication d L a)
  (hφ : ∀ b, vecForm η (θ b).val = vecForm ξ b.val)

include ha hm hφ in
theorem phase_error (g h : G) (u : homogeneousSpace M ξ (d g))
    (v : homogeneousSpace M ξ (d h)) :
    ‖a g h-a h g‖*‖(u.val*v.val) ξ‖ ≤
      ‖(((L g).T u).val*((L h).T v).val-((L h).T v).val*((L g).T u).val) η‖ +
      ‖(u.val*v.val-v.val*u.val) ξ‖ := by
  let p := pairAt d g h u v
  let q : homogeneousSpace M ξ (d (g*h)) :=
    ⟨v.val*u.val,by rw [mul_comm g h]; exact (pairAt d h g v u).property⟩
  have e := lift_reindex d L (mul_comm h g) (pairAt d h g v u) q rfl
  let T := (L (g*h)).T
  have b := norm_add_le ((a g h • (T p).val - a h g • (T q).val) η)
    ((a h g • (T q - T p).val) η)
  have eq : (a g h • (T p).val - a h g • (T q).val) η +
      (a h g • (T q - T p).val) η = ((a g h-a h g) • (T p).val) η := by
    simp only [Submodule.coe_sub,smul_sub,sub_smul,ContinuousLinearMap.sub_apply]
    abel
  rw [eq,ContinuousLinearMap.smul_apply,norm_smul,ContinuousLinearMap.smul_apply,
    norm_smul,ha,one_mul,← map_sub] at b
  rw [hm g h u v p rfl,hm h g v u (pairAt d h g v u) rfl,e]
  unfold T at b
  rw [lift_isometric _ hφ,lift_isometric _ hφ,Submodule.coe_sub,
    ContinuousLinearMap.sub_apply q.val,norm_sub_rev (q.val ξ)] at b
  rw [ContinuousLinearMap.sub_apply (u.val*v.val)]
  exact b

include ha hm hφ in
theorem phase_product_zero {J : Type} {l : Filter J}
    (g h : G) (hne : a g h ≠ a h g) (u : homogeneousSpace M ξ (d g))
    (v : J → homogeneousSpace M ξ (d h))
    (hc : Tendsto (fun i => ‖(u.val*(v i).val-(v i).val*u.val) ξ‖) l (nhds 0))
    (hk : Tendsto (fun i => ‖(((L g).T u).val*((L h).T (v i)).val-
      ((L h).T (v i)).val*((L g).T u).val) η‖) l (nhds 0)) :
    Tendsto (fun i => ‖(u.val*(v i).val) ξ‖) l (nhds 0) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have b := (hk.add hc).div_const ‖a g h-a h g‖
  rw [add_zero,zero_div] at b
  apply squeeze_zero (fun i => norm_nonneg _) _ b
  intro i
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm]
  exact phase_error d L ha hm hφ g h u (v i)

end
end Entropy
