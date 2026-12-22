import Entropy.Matrix.RelativeDelta

namespace Entropy
open WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  (G : ClosedSubmodule ℝ (WithLp 2 (H × K)))

theorem graph_cost_split {t : ℝ} (ht : 0 < t) (v a : H) (b : K)
    (h : toLp 2 (a,b) ∈ G) :
    ‖v-a‖^2 + t * ‖b‖^2 =
      ‖v‖^2 - ⟪v,graphResolvent G t v⟫_ℝ +
        (‖graphResolvent G t v - a‖^2 + t * ‖graphSecond G t v - b‖^2) := by
  have he := graph_variation G ht v a b h
  have hp := graph_variation G ht v _ _ (graph_resolvent_mem G t v)
  rw [inner_sub_left] at he
  rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hp
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real]
  linear_combination hp - 2 * he

theorem graph_cost_min {t : ℝ} (ht : 0 < t) (v : H) :
    ‖v - graphResolvent G t v‖^2 + t * ‖graphSecond G t v‖^2 =
      ‖v‖^2 - ⟪v,graphResolvent G t v⟫_ℝ := by
  rw [graph_cost_split G ht v _ _ (graph_resolvent_mem G t v)]
  simp

end
end Entropy
