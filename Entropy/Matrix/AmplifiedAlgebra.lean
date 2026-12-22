import Entropy.Matrix.TwoRows
import Entropy.Matrix.CyclicSupport
namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ι : Type) [Fintype ι] [DecidableEq ι] (B : VonNeumannAlgebra H)
local notation "E" => PiLp 2 (fun _ : ι => H)

def amplifiedAlgebra := (finiteRows B.commutant ι).commutant

omit [DecidableEq ι] in
theorem amplified_mem {a : H →L[ℂ] H} (ha : a ∈ B) : amplify a ∈ amplifiedAlgebra ι B := by
  unfold amplifiedAlgebra finiteRows
  rw [commutant_commutant]
  exact subset_generatedVN _ ⟨a,ha,rfl⟩

theorem amplified_rep [Nonempty ι] {X : E →L[ℂ] E} (hx : X ∈ amplifiedAlgebra ι B) :
    ∃ a ∈ B, X = amplify a := by
  let i := Classical.arbitrary ι
  let a := rowEntry i i X
  have he (y : E) (j : ι) (b : H →L[ℂ] H) (hb : b ∈ B.commutant) :
      b (X y j) = a (b (y j)) := by
    have hh := DFunLike.congr_fun
      (mem_commutant_iff.mp hx _ (row_block_mem B.commutant i j hb)) y
    have hh' := congrArg (fun z : E => z i) hh
    change oneSlot i (b (X y j)) i = X (oneSlot i (b (y j))) i at hh'
    rw [slot_apply,if_pos rfl] at hh'
    exact hh'
  have hu (y : E) (j : ι) : X y j = a (y j) := he y j 1 B.commutant.one_mem
  refine ⟨a,?_,?_⟩
  · apply (commutant_commutant B).le
    apply mem_commutant_iff.mpr
    intro b hb
    apply ContinuousLinearMap.ext
    intro x
    have hh := he (oneSlot i x) i b hb
    rw [hu,slot_apply,if_pos rfl] at hh
    exact hh
  exact ContinuousLinearMap.ext fun y => PiLp.ext fun j => hu y j

theorem amplified_mono [Nonempty ι] {A : VonNeumannAlgebra H} (h : A ≤ B) :
    amplifiedAlgebra ι A ≤ amplifiedAlgebra ι B := by
  intro X hx
  obtain ⟨a,ha,rfl⟩ := amplified_rep ι A hx
  exact amplified_mem ι B (h ha)
end
end Entropy
