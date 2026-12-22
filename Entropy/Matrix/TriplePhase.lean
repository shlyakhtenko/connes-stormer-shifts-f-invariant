import Entropy.Matrix.TripleInclusions
import Entropy.Matrix.FiniteCorner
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
variable (φ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "G" => WithLp 2 (H × φ.GNS)
local notation "T" => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS)

variable (v : H)
local notation "Ω₁" => cyclicVector (M := vnData B) ψ
local notation "Ω₂" => cyclicVector (M := vnData B) φ
local notation "D" => tripleAlgebra B ψ φ
local notation "η" => tripleVector B ψ φ v


local notation "M" => finiteRows D (Fin 3)
local notation "F" => PiLp 2 (fun _ : Fin 3 => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS))
theorem triple_site_phase [Nontrivial H]
    (hsur : ∀ X ∈ D, ∃ a, X = tripleAction B ψ φ a)
    (W : StandardSubspace F) (hW : W.toClosedSubmodule = realOrbit M η)
    (S : StandardSubspace E) (hS : S.toClosedSubmodule = relativeTomitaGraph B v ψ)
    (t : ℝ) (x : H) :
    modularPhase W t (oneSlot 1 (originIncl B ψ φ x)) =
      oneSlot 1 (originIncl B ψ φ (columnPhase S t x)) := by
  have ht := finite_corner_transfer (0 : Fin 3) 1 (originIncl B ψ φ) (siteIncl B ψ φ) D η
    (tripleAction B ψ φ) (fun a => a.val v) (fun a => ψ.gnsStarAlgHom a Ω₁)
    (triple_action_mem B ψ φ) (triple_action_star B ψ φ) hsur
    (origin_row B ψ φ v) (site_row B ψ φ v)
    (origin_test B ψ φ v) (site_test B ψ φ v) S W (by rw [hS]; rfl) hW
  have hg : conjugateGraph S.toClosedSubmodule := by
    rw [hS]
    exact fun _ _ => relative_graph_rotate B v ψ
  have he := standard_phase_intertwine _ _ _ ht t (firstColumn x)
  rw [finite_corner_column,← column_phase_lift S hg,finite_corner_column] at he
  exact he

theorem triple_joint_phase [Nontrivial H]
    (hsur : ∀ X ∈ D, ∃ a, X = tripleAction B ψ φ a)
    (W : StandardSubspace F) (hW : W.toClosedSubmodule = realOrbit M η)
    (S : StandardSubspace G) (hS : S.toClosedSubmodule = relativeTomitaGraph B v φ)
    (t : ℝ) (x : H) :
    modularPhase W t (oneSlot 2 (originIncl B ψ φ x)) =
      oneSlot 2 (originIncl B ψ φ (columnPhase S t x)) := by
  have ht := finite_corner_transfer (0 : Fin 3) 2 (originIncl B ψ φ) (jointIncl B ψ φ) D η
    (tripleAction B ψ φ) (fun a => a.val v) (fun a => φ.gnsStarAlgHom a Ω₂)
    (triple_action_mem B ψ φ) (triple_action_star B ψ φ) hsur
    (origin_row B ψ φ v) (joint_row B ψ φ v)
    (origin_test B ψ φ v) (joint_test B ψ φ v) S W (by rw [hS]; rfl) hW
  have hg : conjugateGraph S.toClosedSubmodule := by
    rw [hS]
    exact fun _ _ => relative_graph_rotate B v φ
  have he := standard_phase_intertwine _ _ _ ht t (firstColumn x)
  rw [finite_corner_column,← column_phase_lift S hg,finite_corner_column] at he
  exact he
end
end Entropy
