import Entropy.Matrix.TwoRows
import Entropy.Matrix.BoundedModularInvariance

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H)
local notation "E" => PiLp 2 (fun _ : Bool => H)
variable (rowVector : PiLp 2 (fun _ : Bool => H))

theorem two_row_cyclic (hc : DenseRange (fun p : B.toStarSubalgebra × B.toStarSubalgebra =>
    p.1.val (rowVector false) + p.2.val (rowVector true))) :
    DenseRange (fun a : (twoRows B).toStarSubalgebra => a.val rowVector) := by
  let f : (twoRows B).toStarSubalgebra →ₗ[ℂ] PiLp 2 (fun _ : Bool => H) :=
    { toFun a := a.val rowVector, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L := (LinearMap.range f).topologicalClosure
  have h (i : Bool) (x : H) : oneSlot i x ∈ L := by
    refine hc.induction_on (p := fun u => oneSlot i u ∈ L) x
      ((LinearMap.range f).isClosed_topologicalClosure.preimage (oneSlot i).continuous) ?_
    intro p
    apply Submodule.le_topologicalClosure
    refine ⟨⟨rowBlock i false p.1.val + rowBlock i true p.2.val,
      (twoRows B).toStarSubalgebra.add_mem (row_block_mem B _ _ p.1.property)
        (row_block_mem B _ _ p.2.property)⟩,?_⟩
    rw [map_add (oneSlot i)]
    rfl
  intro x
  change x ∈ L
  rw [← slot_sum x]
  exact L.sum_mem fun i _ => h i _

omit [CompleteSpace H] in
theorem row_entry_decomposition (X : E →L[ℂ] E) (i : Bool) :
    X rowVector i = rowEntry i false X (rowVector false) + rowEntry i true X (rowVector true) := by
  have he := congrArg (fun y : E => X y i) (slot_sum rowVector)
  simpa only [Fintype.sum_bool, map_add, PiLp.add_apply, add_comm] using he.symm

theorem two_row_separating (hs : ∀ a ∈ B, ∀ b ∈ B,
    a (rowVector false) + b (rowVector true) = 0 → a = 0 ∧ b = 0) :
    ∀ X ∈ twoRows B, X rowVector = 0 → X = 0 := by
  intro X hx he
  have hz (i : Bool) := hs _ (row_entry_mem B i false hx) _ (row_entry_mem B i true hx)
    (by rw [← row_entry_decomposition, he]; rfl)
  apply ContinuousLinearMap.ext
  intro x
  ext i
  rw [row_entry_decomposition x, (hz i).1, (hz i).2]
  simp

theorem modular_row_entry [Nontrivial H]
    (hc : DenseRange (fun a : (twoRows B).toStarSubalgebra => a.val rowVector))
    (hs : ∀ X ∈ twoRows B, X rowVector = 0 → X = 0) (t : ℝ) (i j : Bool) :
    let W := orbitStandard (twoRows B) rowVector hc hs
    rowEntry i j (modularPhase W t * rowBlock i j 1 * modularPhase W (-t)) ∈ B := by
  simpa only [neg_neg] using row_entry_mem B i j
    (bounded_modular_invariance (twoRows B) rowVector hc hs (-t) (row_block_mem B i j B.one_mem))
theorem modular_row_quotient [Nontrivial H]
    (hc : DenseRange (fun a : (twoRows B).toStarSubalgebra => a.val rowVector))
    (hs : ∀ X ∈ twoRows B, X rowVector = 0 → X = 0)
    {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (j : L →L[ℂ] H) (U V : L →L[ℂ] L) (t : ℝ)
    (hu : ∀ x, modularPhase (orbitStandard (twoRows B) rowVector hc hs) t
      (oneSlot true (j x)) = oneSlot true (j (U x)))
    (hv : ∀ x, modularPhase (orbitStandard (twoRows B) rowVector hc hs) (-t)
      (oneSlot false (j x)) = oneSlot false (j (V x))) :
    ∃ a ∈ B, ∀ x, a (j x) = j ((U * V) x) := by
  refine ⟨_, modular_row_entry B rowVector hc hs t true false, fun x => ?_⟩
  let W := orbitStandard (twoRows B) rowVector hc hs
  change modularPhase W t (rowBlock true false 1
    (modularPhase W (-t) (oneSlot false (j x)))) true = j (U (V x))
  rw [hv]
  have he : rowBlock true false 1 (oneSlot false (j (V x))) = oneSlot true (j (V x)) := by
    change oneSlot true (oneSlot false (j (V x)) false) = _
    rw [slot_apply, if_pos rfl]
  rw [he, hu, slot_apply, if_pos rfl]
end
end Entropy
