import Mathlib.Analysis.Normed.Module.WeakDual
import Entropy.Matrix.ConcretePredual

namespace Entropy
open Filter Topology
noncomputable section

theorem predual_cluster {J X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : StrongDual ℂ X ≃ₗᵢ[ℂ] Y)
    (F : Ultrafilter J) (u : J → Y) {c : ℝ} (hu : ∀ j, ‖u j‖ ≤ c) :
    ∃ a : Y, ‖a‖ ≤ c ∧ ∀ w : X,
      Tendsto (fun j => e.symm (u j) w) (F : Filter J) (𝓝 (e.symm a w)) := by
  let f : J → WeakDual ℂ X := fun j => StrongDual.toWeakDual (e.symm (u j))
  have hm : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ X) c ∈ F.map f := by
    change ∀ᶠ j in (F : Filter J), e.symm (u j) ∈ Metric.closedBall (0 : StrongDual ℂ X) c
    refine Eventually.of_forall fun j => ?_
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact hu j
  obtain ⟨a,ha,ht⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ X) c).ultrafilter_le_nhds' _ hm
  refine ⟨e (WeakDual.toStrongDual a), ?_, fun w => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    change WeakDual.toStrongDual a ∈ Metric.closedBall (0 : StrongDual ℂ X) c at ha
    rwa [Metric.mem_closedBall, dist_zero_right] at ha
  rw [e.symm_apply_apply]
  have ht' : Tendsto f (F : Filter J) (𝓝 a) := ht
  exact (WeakDual.eval_continuous w).continuousAt.tendsto.comp ht'

end
end Entropy
