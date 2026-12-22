import Entropy.Matrix.TracePhase
import Entropy.Matrix.CentralOrbit

namespace Entropy
open WithLp ClosedSubmodule VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "G" => relativeTomitaGraph B v ψ
local notation "P" => modularContraction B v ψ

theorem graph_transport_bound (u : vnData B) (hu : u.val ∈ unitary (H →L[ℂ] H))
    (hp : ∀ a : vnData B, ψ (u * a * star u) = ψ a) (x : H) :
    ‖u.val x‖^2 - ⟪u.val x,P (u.val x)⟫_ℝ + ‖P (u.val x) - u.val (P x)‖^2 ≤
      ‖x‖^2 - ⟪x,P x⟫_ℝ := by
  have hn := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self u.val).mpr hu.1
  let L := ‖u.val x‖^2 - ⟪u.val x,P (u.val x)⟫_ℝ
  have he (z : WithLp 2 (H × ψ.GNS)) (hz : z ∈ G) :
      L + ‖P (u.val x) - u.val z.fst‖^2 ≤ ‖x-z.fst‖^2 + 1 * ‖z.snd‖^2 := by
    refine closure_minimal (s := Set.range (relativeTomitaCore B v ψ))
      (t := {a | L + ‖P (u.val x) - u.val a.fst‖^2 ≤ ‖x-a.fst‖^2 + 1 * ‖a.snd‖^2})
      ?_ (isClosed_le (by fun_prop) (by fun_prop)) hz
    rintro _ ⟨a,rfl⟩
    have h := graph_cost_split G zero_lt_one (u.val x) _ _ (relative_core_mem B v ψ (u*a))
    erw [relative_core_norm B v ψ (u * a), star_mul, mul_assoc u, ← mul_assoc a, ← mul_assoc u, hp] at h
    change ‖u.val x - u.val (a.val v)‖^2 + _ = L + (‖P (u.val x) - u.val (a.val v)‖^2 + _) at h
    rw [← map_sub,hn] at h
    change L + ‖P (u.val x) - u.val (a.val v)‖^2 ≤ ‖x-a.val v‖^2 +
      1 * ‖(relativeTomitaCore B v ψ a).snd‖^2
    rw [relative_core_norm,h,← add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  exact (he _ (graph_resolvent_mem G 1 x)).trans_eq (graph_cost_min G zero_lt_one x)

theorem relative_contraction_commute (u : vnData B) (hu : u.val ∈ unitary (H →L[ℂ] H))
    (hp : ∀ a : vnData B, ψ (u * a * star u) = ψ a) : Commute u.val P := by
  have he : star u * u = 1 := Subtype.ext hu.1
  have hk (a : vnData B) : ψ (star u * a * star (star u)) = ψ a := by
    rw [← hp (star u * a * star (star u)), star_star, ← mul_assoc, ← mul_assoc, show u * star u = 1 from Subtype.ext hu.2,
      one_mul, mul_assoc, show u * star u = 1 from Subtype.ext hu.2, mul_one]
  apply ContinuousLinearMap.ext
  intro x
  have h := graph_transport_bound B v ψ u hu hp x
  have k := graph_transport_bound B v ψ (star u) (by
    change star u.val ∈ unitary (H →L[ℂ] H)
    constructor <;> rw [star_star]
    · exact hu.2
    · exact hu.1) hk (u.val x)
  have hz : (star u).val (u.val x) = x := congrArg (fun y : vnData B => y.val x) he
  rw [hz] at k
  have hl := (le_add_of_nonneg_right (sq_nonneg _)).trans k
  exact (sub_eq_zero.mp (show P (u.val x) - u.val (P x) = 0 from
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P (u.val x) - u.val (P x)‖]))).symm
end
end Entropy
