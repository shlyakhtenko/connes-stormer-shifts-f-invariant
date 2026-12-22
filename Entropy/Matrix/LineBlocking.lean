import Entropy.Matrix.LineInformation
namespace Entropy
open Filter Topology Real
noncomputable section
local notation "Γ" => FreeGroup Unit
local notation "D" => Finset Γ

def offsetEntropy (n : ℕ) : ℝ :=
  negMulLog (n : ℝ)⁻¹ + negMulLog (1 - (n : ℝ)⁻¹)

theorem offset_entropy_zero : Tendsto offsetEntropy atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [offsetEntropy,Function.comp_def] using
    (continuous_negMulLog.continuousAt.tendsto.comp h).add
      (continuous_negMulLog.continuousAt.tendsto.comp (h.const_sub 1))

theorem line_blocking_supremum {a d : D → ℝ}
    (ha : Submodular a) (hi : ∀ g U, a (leftSet g U) = a U) (hz : a ∅ = 0) (hb : lineLower a)
    {r : ℝ} (hr : Tendsto (fun n : ℕ => (a (lineBlock n) - d (lineBlock n)) / n) atTop (𝓝 r))
    {S : Set ℝ} (hu : ∀ x ∈ S, x ≤ r)
    (hblocks : ∀ n : ℕ, 0 < n → ∃ x ∈ S, (f a).toReal -
      (offsetEntropy n + d (lineBlock n) / n) ≤ x) :
    IsLUB S r := by
  have h := ((line_limit ha hi hz hb).2.1.sub hr)
  have ht := tendsto_const_nhds (x := (f a).toReal) |>.sub (offset_entropy_zero.add h)
  rw [zero_add,sub_sub_cancel] at ht
  refine ⟨fun x => hu x,fun b hb' => le_of_tendsto ht ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨x,hx,hb''⟩ := hblocks n hn
  rw [sub_div,sub_sub_cancel]
  exact hb''.trans (hb' hx)
end
end Entropy
