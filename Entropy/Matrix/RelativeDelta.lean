import Entropy.Matrix.RelativeGraph

namespace Entropy
open WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  (G : ClosedSubmodule ℝ (WithLp 2 (H × K)))

/-- The positive relation G*G, including a possible multivalued part. -/
def graphDelta (x z : H) : Prop :=
  ∃ y : K, toLp 2 (x,y) ∈ G ∧ ∀ a b, toLp 2 (a,b) ∈ G → ⟪z,a⟫_ℝ = ⟪y,b⟫_ℝ

omit [CompleteSpace H] [CompleteSpace K] in
theorem graph_delta_monotone {x z u w : H} (hx : graphDelta G x z) (hu : graphDelta G u w) :
    0 ≤ ⟪z-w,x-u⟫_ℝ := by
  obtain ⟨y,hy,h⟩ := hx
  obtain ⟨v,hv,k⟩ := hu
  have hm : toLp 2 (x-u,y-v) ∈ G := G.sub_mem hy hv
  rw [inner_sub_left,h _ _ hm,k _ _ hm,← inner_sub_left]
  exact real_inner_self_nonneg

theorem graph_resolvent_iff {t : ℝ} (ht : 0 < t) (v x : H) :
    graphDelta G x (t⁻¹ • (v-x)) ↔ x = graphResolvent G t v := by
  have h : graphDelta G (graphResolvent G t v) (t⁻¹ • (v-graphResolvent G t v)) := by
    refine ⟨_,graph_resolvent_mem G t v,?_⟩
    intro a b hb
    rw [real_inner_smul_left,graph_variation G ht v a b hb,inv_mul_cancel_left₀ ht.ne']
  refine ⟨fun hx => ?_,fun e => e.symm ▸ h⟩
  have hp := graph_delta_monotone G hx h
  rw [← smul_sub,sub_sub_sub_cancel_left,← neg_sub x (graphResolvent G t v),
    real_inner_smul_left,inner_neg_left] at hp
  apply sub_eq_zero.mp
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (le_antisymm
    (neg_nonneg.mp (nonneg_of_mul_nonneg_right hp (inv_pos.mpr ht))) real_inner_self_nonneg)

end
end Entropy
