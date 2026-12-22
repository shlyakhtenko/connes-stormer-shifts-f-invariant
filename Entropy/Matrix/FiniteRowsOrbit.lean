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

omit [CompleteSpace H] in
theorem finite_entry_decomposition (X : E →L[ℂ] E) (i : ι) :
    X u i = ∑ j, rowEntry i j X (u j) := by
  have he := congrArg ((PiLp.proj 2 _ i).comp X) (slot_sum u)
  rw [map_sum] at he
  exact he.symm

theorem finite_rows_cyclic (hc : DenseRange
    (fun p : ι → B.toStarSubalgebra => ∑ i, (p i).val (u i))) :
    DenseRange (fun a : (finiteRows B ι).toStarSubalgebra => a.val u) := by
  let f : (finiteRows B ι).toStarSubalgebra →ₗ[ℂ] PiLp 2 (fun _ : ι => H) :=
    { toFun a := a.val u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L := (LinearMap.range f).topologicalClosure
  have h (i : ι) (x : H) : oneSlot i x ∈ L := by
    refine hc.induction_on (p := fun z => oneSlot i z ∈ L) x
      ((LinearMap.range f).isClosed_topologicalClosure.preimage (oneSlot i).continuous) ?_
    intro p
    apply Submodule.le_topologicalClosure
    refine ⟨⟨∑ j, rowBlock i j (p j).val,
      (finiteRows B ι).toStarSubalgebra.sum_mem (fun j _ => row_block_mem B _ _ (p j).property)⟩,?_⟩
    change (∑ j, rowBlock i j (p j).val) u = oneSlot i (∑ j, (p j).val (u j))
    rw [map_sum,ContinuousLinearMap.sum_apply]
    rfl
  intro x
  change x ∈ L
  rw [← slot_sum x]
  exact L.sum_mem fun i _ => h i _

theorem finite_rows_separating (hs : ∀ a : ι → H →L[ℂ] H, (∀ j, a j ∈ B) →
    ∑ j, a j (u j) = 0 → ∀ j, a j = 0) :
    ∀ X ∈ finiteRows B ι, X u = 0 → X = 0 := by
  intro X hx he
  have hz (i : ι) := hs (fun j => rowEntry i j X) (fun j => row_entry_mem B i j hx)
    (by rw [← finite_entry_decomposition, he]; rfl)
  apply ContinuousLinearMap.ext
  intro x
  ext i
  rw [finite_entry_decomposition x]
  simp [hz]
end
end Entropy
