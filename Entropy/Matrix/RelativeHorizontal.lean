import Entropy.Matrix.FiniteGNSColumns
import Entropy.Matrix.RelativeAxes

namespace Entropy
open WithLp ClosedSubmodule VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "Ω" => cyclicVector (M := vnData B) ψ

theorem relative_horizontal_zero (hs : ∀ a ∈ B, a v = 0 → a = 0)
    (c : ℝ) (hd : ∀ a : vnData B, ‖a.val v‖^2 ≤ c * (ψ (star a * a)).re)
    (x : H) (h : toLp 2 (x,0) ∈ relativeTomitaGraph B v ψ) : x = 0 := by
  have htest (b : B.commutant.toStarSubalgebra) :
      ‖⟪b.val x,v⟫_ℂ‖^2 ≤ ‖b.val v‖^2 * (c * ‖(0 : ψ.GNS)‖^2) := by
    refine closure_minimal (s := Set.range (relativeTomitaCore B v ψ))
      (t := {z | ‖⟪b.val z.fst,v⟫_ℂ‖^2 ≤ ‖b.val v‖^2 * (c * ‖z.snd‖^2)})
      ?_ (isClosed_le (by fun_prop) (by fun_prop)) h
    rintro _ ⟨a,rfl⟩
    change ‖⟪b.val (a.val v),v⟫_ℂ‖^2 ≤ ‖b.val v‖^2 *
      (c * ‖(relativeTomitaCore B v ψ a).snd‖^2)
    have he := mem_commutant_iff.mp b.property a.val a.property
    have ha := hd (star a)
    rw [star_star] at ha
    rw [relative_core_norm, ← ContinuousLinearMap.mul_apply, ← he, ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans
      ((mul_pow _ _ _).le.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _)))
  apply ext_inner_right ℂ
  refine fun z => (separating_opposite_cyclic B v hs).induction_on
    (p := fun u => ⟪x,u⟫_ℂ = ⟪(0:H),u⟫_ℂ) z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  have hh := htest (star b)
  change ‖⟪star b.val x,v⟫_ℂ‖^2 ≤ _ at hh
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero] at hh
  rw [inner_zero_left]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg ⟪x,b.val v⟫_ℂ])
end
end Entropy
