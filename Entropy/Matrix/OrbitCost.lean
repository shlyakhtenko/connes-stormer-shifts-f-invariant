import Entropy.Matrix.OrbitJoin

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (v : H)

variable {I : Type} [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hm : ∀ X, f X ∈ M) (he : ∀ X, Commute (orbitSupport M v) (f X))
local notation "p" => orbitSupport M v
local notation "u" => orbitPoint M v

theorem orbit_support_star : star (orbitSupport M v) = orbitSupport M v :=
  (isSelfAdjoint_starProjection _).star_eq

theorem orbit_unit_vector (i k : I) :
    (siteUnit (orbitChart M v f hm he) i k u).val = siteUnit f i k v :=
  orbit_compress_reducing M v (hm _) (he _) u

include hm he in
theorem orbit_unit_fixed (i k : I) : orbitSupport M v (siteUnit f i k v) = siteUnit f i k v := by
  rw [← orbit_unit_vector M v f hm he,orbit_support_fixed]

theorem orbit_energy {x : H →L[ℂ] H} (hx : x ∈ M) :
    traceEnergy (orbitChart M v f hm he) u (orbitCompress M v x) =
      traceEnergy f v (p * x * p) := by
  unfold traceEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [← Submodule.norm_coe,orbit_compress_apply M v hx,orbit_unit_vector,
    ContinuousLinearMap.mul_apply,orbit_unit_fixed M v f hm he]
  rfl

theorem orbit_cost {x : H →L[ℂ] H} (hx : x ∈ M) (t : ℝ) :
    siteCost (orbitChart M v f hm he) u t (orbitCompress M v x) =
      siteCost f v t (p * x * p) := by
  have hv : p v = v := orbit_support_fixed M v u
  unfold siteCost
  rw [orbit_compress_star,orbit_energy M v f hm he (M.toStarSubalgebra.star_mem' hx),
    star_mul,star_mul,orbit_support_star,← mul_assoc,← Submodule.norm_coe,
    Submodule.coe_sub,orbit_compress_apply M v hx,ContinuousLinearMap.mul_apply,hv]
  rfl

include hm he in
theorem projected_cost_le (x : H →L[ℂ] H) {t : ℝ} (ht : 0 ≤ t) :
    siteCost f v t (p * x * p) ≤ siteCost f v t x := by
  have hv : p v = v := orbit_support_fixed M v u
  have hl (y : H) : ‖p y‖^2 ≤ ‖y‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((vectorOrbit M.commutant v).norm_starProjection_apply_le y) 2
  unfold siteCost
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ht)
  · have h := hl (v - x v)
    rw [map_sub,hv] at h
    rw [ContinuousLinearMap.mul_apply,hv]
    exact h
  rw [star_mul,star_mul,orbit_support_star,← mul_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  rw [ContinuousLinearMap.mul_apply,orbit_unit_fixed M v f hm he]
  exact hl _
end
end Entropy
