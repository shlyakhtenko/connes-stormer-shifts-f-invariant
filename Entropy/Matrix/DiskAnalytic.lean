import Mathlib.Analysis.Complex.LocallyUniformLimit
import Entropy.Matrix.DiskSeries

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

def diskSeries (Y : H →L[ℂ] H) (u : H) (z : ℂ) :=
  ∑' n : ℕ, diskTerm S Y ((F^4) u) n z

omit [Nontrivial H] in
theorem disk_inv_diff {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (diskInv S) z :=
  (show DifferentiableAt ℂ (diskDen S) z by unfold diskDen; fun_prop).inverse (disk_unit S hz)

omit [Nontrivial H] in
theorem disk_term_diff (Y : H →L[ℂ] H) (v : H) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (diskTerm S Y v n) z := by
  have hi := disk_inv_diff S hz
  have hm : DifferentiableAt ℂ (diskMap S) z :=
    (show DifferentiableAt ℂ (diskNum S) z by unfold diskNum; fun_prop).mul hi
  unfold diskTerm
  fun_prop

theorem disk_series_diff (Y : H →L[ℂ] H) (u : H) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (diskSeries S Y u) z := by
  let L := ‖diskInv S z‖ + 1
  let U := {w : ℂ | ‖w‖ < 1 ∧ ‖diskInv S w‖ < L}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact inter_mem (continuous_norm.continuousAt.eventually (gt_mem_nhds hw.1))
      ((disk_inv_diff S hw.1).continuousAt.norm.eventually (gt_mem_nhds hw.2))
  have hmem : z ∈ U := ⟨hz,lt_add_one _⟩
  let v := (F^4) u
  have hd : DifferentiableOn ℂ (diskSeries S Y u) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      («F» := fun n => diskTerm S Y v n) ((summable_offset S u).mul_left (L * ‖Y‖))
      (fun n w hw => (disk_term_diff S Y v n hw.1).differentiableWithinAt) hU ?_
    intro n w hw
    exact (disk_term_bound S Y v n hw.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw.2.le (norm_nonneg _)) (norm_nonneg _))
  exact hd.differentiableAt (hU.mem_nhds hmem)

end
end Entropy
