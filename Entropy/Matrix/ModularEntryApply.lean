import Entropy.Matrix.FiniteRowComparison
import Entropy.Matrix.BoundedModularInvariance

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [DecidableEq ι] (B : VonNeumannAlgebra H)
local notation "E" => PiLp 2 (fun _ : ι => H)
variable (u : PiLp 2 (fun _ : ι => H))

theorem modular_entry_apply [Nontrivial H] [Nonempty ι]
    (hc : DenseRange (fun a : (finiteRows B ι).toStarSubalgebra => a.val u))
    (hs : ∀ X ∈ finiteRows B ι, X u = 0 → X = 0)
    (t : ℝ) (i j : ι) :
    let W := orbitStandard (finiteRows B ι) u hc hs
    ∃ a ∈ B, ∀ x y : H,
      modularPhase W (-t) (oneSlot j x) = oneSlot j y →
      a x = modularPhase W t (oneSlot i y) i := by
  intro W
  let X := modularPhase W t * rowBlock i j 1 * modularPhase W (-t)
  have hx : X ∈ finiteRows B ι := by
    simpa only [neg_neg] using
      bounded_modular_invariance (finiteRows B ι) u hc hs (-t) (row_block_mem B i j B.one_mem)
  refine ⟨_,row_entry_mem B i j hx,?_⟩
  intro x y hy
  change modularPhase W t (rowBlock i j 1 (modularPhase W (-t) (oneSlot j x))) i = modularPhase W t (oneSlot i y) i
  rw [hy]
  have he : rowBlock i j 1 (oneSlot j y) = oneSlot i y := by
    change oneSlot i (oneSlot j y j) = _
    rw [slot_apply, if_pos rfl]
  rw [he]
end
end Entropy
