import Entropy.Matrix.LiftCocycle

namespace Entropy
open Filter
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}

theorem lift_isometric (L : HomogeneousLift M ξ N η θ t)
    (hφ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (u : homogeneousSpace M ξ t) : ‖(L.T u).val η‖ = ‖u.val ξ‖ := by
  obtain ⟨a,h,k⟩ := (L.inner u u).1
  have e := hφ a
  rw [← h,← k] at e
  change ⟪η,star (L.T u).val ((L.T u).val η)⟫_ℂ = ⟪ξ,star u.val (u.val ξ)⟫_ℂ at e
  simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at e
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),e]

variable {G : Type} [CommGroup G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))
  {a : G → G → ℂ} (hm : liftMultiplication d L a)
  (hφ : ∀ b, vecForm η (θ b).val = vecForm ξ b.val)

include hm hφ in
theorem commutator_phase (g h : G) (u : homogeneousSpace M ξ (d g))
    (v : homogeneousSpace M ξ (d h)) (he : u.val*v.val = v.val*u.val) :
    ‖(((L g).T u).val*((L h).T v).val-((L h).T v).val*((L g).T u).val) η‖ =
      ‖a g h-a h g‖*‖(u.val*v.val) ξ‖ := by
  have e := lift_reindex d L (mul_comm g h) (pairAt d g h u v) (pairAt d h g v u) he
  rw [hm g h u v (pairAt d g h u v) rfl,hm h g v u (pairAt d h g v u) rfl,← e,
    ← sub_smul,ContinuousLinearMap.smul_apply,norm_smul,lift_isometric _ hφ]
  rfl

include hm hφ in
theorem phase_symmetric (g h : G) (u : homogeneousSpace M ξ (d g))
    {I : Type} {l : Filter I} [l.NeBot] (v : I → homogeneousSpace M ξ (d h))
    (he : ∀ᶠ i in l, u.val*(v i).val = (v i).val*u.val)
    {r : ℝ} (hr : 0 < r) (hn : ∀ᶠ i in l, r ≤ ‖(u.val*(v i).val) ξ‖)
    (hc : Filter.Tendsto (fun i =>
      ‖(((L g).T u).val*((L h).T (v i)).val-((L h).T (v i)).val*((L g).T u).val) η‖)
      l (nhds 0)) : a g h = a h g := by
  by_contra hne
  have hp := mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hr
  obtain ⟨i,hi,hi',hi''⟩ := (he.and (hn.and (hc.eventually (gt_mem_nhds hp)))).exists
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hi' (norm_nonneg (a g h-a h g))).trans_eq
    (commutator_phase d L hm hφ g h u (v i) hi).symm)) hi''

end
end Entropy
