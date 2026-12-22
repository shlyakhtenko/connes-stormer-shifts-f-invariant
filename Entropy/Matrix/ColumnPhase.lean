import Entropy.Matrix.PhaseColumn

namespace Entropy
open WithLp ClosedSubmodule
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial H] (W : StandardSubspace (WithLp 2 (H × K))) (hg : conjugateGraph W.toClosedSubmodule)

def columnPhase (r : ℝ) : H →L[ℂ] H :=
  (fstL 2 ℂ H K).comp ((modularPhase W r).comp firstColumn)

include hg in
theorem column_phase_lift (r : ℝ) (x : H) :
    firstColumn (columnPhase W r x) = modularPhase W r (firstColumn x) :=
  (graph_column_phase W hg r x).symm

theorem column_phase_zero : columnPhase W 0 = 1 := by
  unfold columnPhase
  rw [modularPhase_zero]
  rfl

include hg in
theorem column_phase_add (r s : ℝ) :
    columnPhase W (r+s) = columnPhase W r * columnPhase W s := by
  apply ContinuousLinearMap.ext
  intro x
  change (modularPhase W (r+s) (firstColumn x)).fst =
    (modularPhase W r (firstColumn (columnPhase W s x))).fst
  rw [column_phase_lift W hg, modularPhase_add]
  rfl

include hg in
theorem column_phase_star (r : ℝ) : star (columnPhase W r) = columnPhase W (-r) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  change ⟪x,(modularPhase W r (firstColumn y)).fst⟫_ℂ =
    ⟪(modularPhase W (-r) (firstColumn x)).fst,y⟫_ℂ
  rw [← column_inner, ← modularPhase_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, ← column_phase_lift W hg, column_inner]
  rfl

include hg in
theorem column_phase_unitary (r : ℝ) : columnPhase W r ∈ unitary (H →L[ℂ] H) := by
  constructor <;> rw [column_phase_star W hg, ← column_phase_add W hg] <;>
    simp [column_phase_zero]

theorem column_phase_strong (x : H) : Continuous (fun r => columnPhase W r x) :=
  (fstL 2 ℂ H K).continuous.comp (modularPhase_strong W (firstColumn x))

end
end Entropy
