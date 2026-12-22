import Entropy.Matrix.TomitaOffset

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

def diskDen (z : ℂ) : H →L[ℂ] H := 1 + z • D
def diskNum (z : ℂ) : H →L[ℂ] H := D + z • (1 : H →L[ℂ] H)
def diskInv (z : ℂ) := Ring.inverse (diskDen S z)
def diskMap (z : ℂ) := diskNum S z * diskInv S z

theorem disk_unit {z : ℂ} (hz : ‖z‖ < 1) : IsUnit (diskDen S z) := by
  rw [diskDen,← sub_neg_eq_add]
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_neg,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (offset_contraction S)).trans_lt hz

theorem disk_cancel {z : ℂ} (hz : ‖z‖ < 1) (x : H) :
    diskDen S z (diskInv S z x) = x :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel _ (disk_unit S hz)) x

theorem disk_contracts {z : ℂ} (hz : ‖z‖ < 1) (x : H) :
    ‖diskNum S z x‖ ≤ ‖diskDen S z x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [diskNum,diskDen,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,norm_add_sq (𝕜 := ℂ),norm_smul,inner_smul_right,
    offset_symmetric]
  have h₀ : ‖D x‖ ≤ ‖x‖ :=
    ((D).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (offset_contraction S))
  have h := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg z) hz.le (n := 2)))
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h₀ 2))
  linarith only [h]

theorem disk_contraction {z : ℂ} (hz : ‖z‖ < 1) : ‖diskMap S z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (disk_contracts S hz (diskInv S z x)).trans (by rw [disk_cancel S hz])

end
end Entropy
