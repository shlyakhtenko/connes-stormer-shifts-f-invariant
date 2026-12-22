import Entropy.Matrix.TwoRows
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

theorem shared_modular_entry [Nontrivial H] [Nonempty ι]
    (hc : DenseRange (fun a : (finiteRows B ι).toStarSubalgebra => a.val u))
    (hs : ∀ X ∈ finiteRows B ι, X u = 0 → X = 0)
    (t : ℝ) (i j : ι) :
    let W := orbitStandard (finiteRows B ι) u hc hs
    ∃ a ∈ B, ∀ x y z : H,
      modularPhase W (-t) (oneSlot j x) = oneSlot j y →
      modularPhase W t (oneSlot i y) = oneSlot i z → a x = z := by
  intro W
  let X := modularPhase W t * rowBlock i j 1 * modularPhase W (-t)
  have hx : X ∈ finiteRows B ι := by
    simpa only [neg_neg] using
      bounded_modular_invariance (finiteRows B ι) u hc hs (-t) (row_block_mem B i j B.one_mem)
  refine ⟨_,row_entry_mem B i j hx,?_⟩
  intro x y z hy hz
  change modularPhase W t (rowBlock i j 1 (modularPhase W (-t) (oneSlot j x))) i = z
  rw [hy]
  have he : rowBlock i j 1 (oneSlot j y) = oneSlot i y := by
    change oneSlot i (oneSlot j y j) = _
    rw [slot_apply, if_pos rfl]
  rw [he,hz,slot_apply,if_pos rfl]
end
end Entropy
