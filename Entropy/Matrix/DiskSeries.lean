import Entropy.Matrix.DiskEquation
import Entropy.Matrix.OffsetDecay

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S
local notation "C" => tomitaDifference S

open Filter Topology
variable [Nontrivial H]

def diskTerm (Y : H →L[ℂ] H) (v : H) (n : ℕ) (z : ℂ) :=
  ((diskMap S z)^n) (diskInv S z (Y ((D^n) v)))

theorem disk_term_bound (Y : H →L[ℂ] H) (v : H) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖diskTerm S Y v n z‖ ≤ (‖diskInv S z‖ * ‖Y‖) * ‖(D^n) v‖ := by
  apply (((diskMap S z)^n).le_opNorm _).trans
  have hn := (norm_pow_le (diskMap S z) n).trans
    (pow_le_one₀ (norm_nonneg _) (disk_contraction S hz))
  apply (mul_le_of_le_one_left (norm_nonneg _) hn).trans
  rw [mul_assoc]
  exact ((diskInv S z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (Y.le_opNorm _) (norm_nonneg _))

theorem disk_series_solution (Y x : H →L[ℂ] H) {z : ℂ} (hz : ‖z‖ < 1)
    (he : ∀ v, diskDen S z (x v) - diskNum S z (x (D v)) = Y v) (u : H) :
    ∑' n : ℕ, diskTerm S Y ((F^4) u) n z = x ((F^4) u) := by
  let v := (F^4) u
  let T := diskMap S z
  let r := fun n : ℕ => (T^n) (x ((D^n) v))
  have hv : Summable (fun n : ℕ => ‖(D^n) v‖) := summable_offset S u
  have hd : Summable (fun n : ℕ => diskTerm S Y v n z) :=
    Summable.of_norm_bounded (hv.mul_left (‖diskInv S z‖ * ‖Y‖))
      (fun n => disk_term_bound S Y v n hz)
  have hr : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (hv.mul_left ‖x‖).tendsto_atTop_zero
    intro n
    apply ((T^n).le_opNorm _).trans
    have hn : ‖T^n‖ ≤ 1 := (norm_pow_le T n).trans
      (pow_le_one₀ (norm_nonneg _) (disk_contraction S hz))
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans (x.le_opNorm _)
  have ht (n : ℕ) : diskTerm S Y v n z = r n - r (n+1) := by
    dsimp only [r,diskTerm,T]
    rw [pow_succ (diskMap S z),pow_succ' D,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,← map_sub]
    exact congrArg ((diskMap S z)^n) (eq_sub_of_add_eq
      (disk_iterate_step S hz Y x he ((D^n) v)).symm)
  apply tendsto_nhds_unique hd.hasSum.tendsto_sum_nat
  have h₀ : r 0 = x v := by simp [r]
  have hl := (tendsto_const_nhds (x := x v)).sub hr
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards with n
  simp only [ht,Finset.sum_range_sub',h₀]

end
end Entropy
