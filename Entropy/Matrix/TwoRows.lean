import Entropy.Matrix.FiniteChainBound
import Entropy.Matrix.GraphTest

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => PiLp 2 (fun _ : ι => H)

variable (ι) in
def finiteRows : VonNeumannAlgebra E :=
  operatorsCommutant ((fun a : H →L[ℂ] H => (amplify a : E →L[ℂ] E)) ''
    (B.commutant : Set (H →L[ℂ] H)))

abbrev twoRows := finiteRows B Bool

omit [CompleteSpace H] in
theorem finite_slot_pair (y : E) (i : ι) (w : H) : ⟪y,oneSlot i w⟫_ℂ = ⟪y i,w⟫_ℂ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single i]
  · simp [slot_apply]
  · intro j _ h
    simp [slot_apply,h]
  · simp

omit [CompleteSpace H] in
theorem finite_slot_pair_left (y : E) (i : ι) (w : H) : ⟪oneSlot i w,y⟫_ℂ = ⟪w,y i⟫_ℂ := by
  rw [← inner_conj_symm,finite_slot_pair,inner_conj_symm]

def rowBlock (i j : ι) (a : H →L[ℂ] H) : E →L[ℂ] E :=
  (oneSlot i).comp (a.comp (PiLp.proj 2 _ j))

def rowEntry (i j : ι) (X : E →L[ℂ] E) : H →L[ℂ] H :=
  (PiLp.proj 2 _ i).comp (X.comp (oneSlot j))

theorem row_block_star (i j : ι) (a : H →L[ℂ] H) :
    star (rowBlock i j a) = rowBlock j i (star a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  change ⟪x,oneSlot i (a (y j))⟫_ℂ = ⟪oneSlot j (star a (x i)),y⟫_ℂ
  rw [finite_slot_pair,finite_slot_pair_left,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

theorem row_entry_star (i j : ι) (X : E →L[ℂ] E) :
    rowEntry i j (star X) = star (rowEntry j i X) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint (rowEntry j i X),ContinuousLinearMap.adjoint_inner_left]
  change ⟪star X (oneSlot j x) i,y⟫_ℂ = ⟪x,X (oneSlot i y) j⟫_ℂ
  rw [← finite_slot_pair, ← finite_slot_pair_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

theorem row_block_mem (i j : ι) {a : H →L[ℂ] H} (ha : a ∈ B) :
    rowBlock i j a ∈ finiteRows B ι := by
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  rintro _ ⟨b,hb,rfl⟩
  have h (k l : ι) (c : H →L[ℂ] H) (hc : c ∈ B) :
      amplify b * rowBlock k l c = rowBlock k l c * amplify b := by
    apply ContinuousLinearMap.ext
    intro x
    change amplify b (oneSlot k (c (x l))) = oneSlot k (c (b (x l)))
    rw [← slot_amplify, ← ContinuousLinearMap.mul_apply,
      ← mem_commutant_iff.mp hb _ hc, ContinuousLinearMap.mul_apply]
  have hh := congrArg star (h j i _ (B.toStarSubalgebra.star_mem' ha))
  rw [star_mul, star_mul, row_block_star, star_star] at hh
  exact ⟨h i j a ha,hh.symm⟩

theorem row_entry_mem (i j : ι) {X : E →L[ℂ] E} (hx : X ∈ finiteRows B ι) :
    rowEntry i j X ∈ B := by
  have h := (StarSubalgebra.mem_centralizer_iff ℂ).mp
    (show X ∈ (finiteRows B ι).toStarSubalgebra from hx)
  apply (commutant_commutant B).le
  apply mem_commutant_iff.mpr
  intro b hb
  have he : amplify b * X = X * amplify b := (h _ ⟨b,hb,rfl⟩).1
  apply ContinuousLinearMap.ext
  intro x
  change b (X (oneSlot j x) i) = X (oneSlot j (b x)) i
  rw [slot_amplify]
  exact congrArg (fun A : E →L[ℂ] E => A (oneSlot j x) i) he
end
end Entropy
