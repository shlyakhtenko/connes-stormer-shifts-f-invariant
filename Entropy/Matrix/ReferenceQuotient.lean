import Entropy.Matrix.CornerPush
import Entropy.Matrix.CornerPull
import Entropy.Matrix.ColumnPhase

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "E" => WithLp 2 (H × ψ.GNS)
local notation "Ω" => cyclicVector (M := vnData B) ψ
variable (v : H)
local notation "D" => pairAlgebra B ψ
local notation "F" => PiLp 2 (fun _ : Bool => WithLp 2 (H × ψ.GNS))
local notation "η" => referenceRows B ψ v

theorem reference_quotient_mem [Nontrivial H] [Fintype ι] (w : ι → H)
    (hw : ∀ a : vnData B, ψ a = ∑ i, ⟪w i,a.val (w i)⟫_ℂ)
    (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
    (hs : ∀ a ∈ B, a v = 0 → a = 0)
    (c : ℝ) (hd : ∀ a : vnData B, ‖a.val v‖^2 ≤ c * (ψ (star a * a)).re)
    (W : StandardSubspace E) (he : W.toClosedSubmodule = relativeTomitaGraph B v ψ)
    (t : ℝ) :
    columnPhase W t * modularPhase (orbitStandard B v hc hs) (-t) ∈ B := by
  have h₁ := reference_cyclic B ψ v hc
  have h₂ := reference_separating B ψ v w hw hs c hd
  let T := orbitStandard (twoRows D) η h₁ h₂
  have h₀ : preservesStandard rowDiagonal (orbitStandard B v hc hs) T :=
    ⟨reference_diagonal_push B ψ v,fun y hy => (reference_pull B ψ v w hw y hy).1⟩
  have h₃ : preservesStandard rowCross W T := by
    unfold preservesStandard
    rw [he]
    exact ⟨reference_cross B ψ v,fun y hy => (reference_pull B ψ v w hw y hy).2⟩
  have hg : conjugateGraph W.toClosedSubmodule := by
    rw [he]
    exact fun _ _ => relative_graph_rotate B v ψ
  have hu (x : H) : modularPhase T t (oneSlot true (firstColumn x)) =
      oneSlot true (firstColumn (columnPhase W t x)) := by
    rw [← row_cross_column,standard_phase_intertwine _ _ _ h₃,← column_phase_lift W hg,
      row_cross_column]
  obtain ⟨a,ha,ea⟩ := modular_row_quotient D η h₁ h₂ firstColumn (columnPhase W t)
    (modularPhase (orbitStandard B v hc hs) (-t)) t hu
    (standard_phase_intertwine _ _ _ h₀ (-t))
  have eq : pairCompression B ψ a = columnPhase W t * modularPhase (orbitStandard B v hc hs) (-t) :=
    ContinuousLinearMap.ext fun x => by
      have hh := congrArg (fun u : E => u.ofLp.1) (ea x)
      exact hh
  exact eq ▸ pair_compression_mem B ψ ha
end
end Entropy
