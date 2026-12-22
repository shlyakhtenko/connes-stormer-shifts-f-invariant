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

theorem frame_mass {I : Type} [Fintype I] (v : I → H →L[ℂ] H)
    (hv : ∑ i, v i*star (v i) = 1) (w : H) :
    ∑ i, ‖star (v i) w‖^2 = ‖w‖^2 := by
  have h := congrArg (fun a : H →L[ℂ] H => ⟪w,a w⟫_ℂ) hv
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.one_apply,inner_sum,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint] at h
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ),ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,← map_sum,h]

theorem frame_mass_limit {I J : Type} [Fintype I] {l : Filter J} [l.NeBot]
    (v : J → I → H →L[ℂ] H) (hv : ∀ j, ∑ i, v j i*star (v j i) = 1)
    (w : H) (h : ∀ i, Tendsto (fun j => ‖star (v j i) w‖) l (nhds 0)) :
    w = 0 := by
  have k := tendsto_finsetSum Finset.univ (fun i _ => (h i).pow 2)
  simp only [frame_mass _ (hv _) w,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero] at k
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds k))

end
end Entropy
