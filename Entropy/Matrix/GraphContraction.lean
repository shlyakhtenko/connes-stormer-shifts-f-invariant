import Entropy.Matrix.RelativeMinimum

namespace Entropy
open WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  (G : ClosedSubmodule ℝ (WithLp 2 (H × K)))

def graphContraction : H →L[ℝ] H :=
  (fstL 2 ℝ H K).comp (((scaledRelation G 1).toSubmodule.starProjection).comp
    ((prodContinuousLinearEquiv 2 ℝ H K).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] K))))

theorem graph_contraction_apply (x : H) :
    graphContraction G x = graphResolvent G 1 x := rfl

theorem graph_contraction_symm (x y : H) :
    ⟪graphContraction G x,y⟫_ℝ = ⟪x,graphContraction G y⟫_ℝ := by
  have h := (scaledRelation G 1).toSubmodule.inner_starProjection_left_eq_right
    (toLp 2 (x,(0:K))) (toLp 2 (y,(0:K)))
  rw [prod_inner_apply,prod_inner_apply] at h
  simpa only [ofLp_toLp,inner_zero_right,inner_zero_left,add_zero] using h

theorem graph_contraction_bounds (x : H) :
    0 ≤ ⟪graphContraction G x,x⟫_ℝ ∧ ⟪graphContraction G x,x⟫_ℝ ≤ ‖x‖^2 := by
  rw [graph_contraction_apply,real_inner_comm]
  have h := graph_variation G zero_lt_one x _ _ (graph_resolvent_mem G 1 x)
  rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  constructor
  · linarith [sq_nonneg ‖graphResolvent G 1 x‖,sq_nonneg ‖graphSecond G 1 x‖]
  have hm : 0 ≤ ‖x‖^2 - ⟪x,graphResolvent G 1 x⟫_ℝ := by
    rw [← graph_cost_min G zero_lt_one x]
    positivity
  exact sub_nonneg.mp hm

theorem graph_delta_iff (x z : H) : graphDelta G x z ↔ graphContraction G (x+z) = x := by
  simpa only [inv_one,one_smul,add_sub_cancel_left,graph_contraction_apply,eq_comm] using
    graph_resolvent_iff G zero_lt_one (x+z) x

theorem graph_resolvent_from_contraction {t : ℝ} (ht : 0 < t) (v w : H)
    (hw : graphContraction G w + t • (w - graphContraction G w) = v) :
    graphResolvent G t v = graphContraction G w := by
  symm
  apply (graph_resolvent_iff G ht v _).mp
  rw [graph_delta_iff,← hw,add_sub_cancel_left,inv_smul_smul₀ ht.ne',add_sub_cancel]

end
end Entropy
