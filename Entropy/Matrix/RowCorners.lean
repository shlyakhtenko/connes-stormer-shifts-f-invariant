import Entropy.Matrix.StandardTransfer
import Entropy.Matrix.RelativeLogColumn

namespace Entropy
open WithLp
open scoped InnerProductSpace
noncomputable section
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "E" => WithLp 2 (H × K)
local notation "F" => PiLp 2 (fun _ : Bool => WithLp 2 (H × K))

def rowDiagonal : H →L[ℂ] F := (oneSlot false).comp firstColumn

def secondColumn : K →L[ℂ] E :=
  (prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap.comp
    ((0 : K →L[ℂ] H).prod (ContinuousLinearMap.id ℂ K))

def rowCross : E →L[ℂ] F :=
  (oneSlot true).comp (firstColumn.comp (fstL 2 ℂ H K)) +
    (oneSlot false).comp (secondColumn.comp (sndL 2 ℂ H K))

theorem row_diagonal_adjoint (y : F) :
    ContinuousLinearMap.adjoint rowDiagonal y = (y false).ofLp.1 := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪y,oneSlot false (toLp 2 (x,(0 : K)))⟫_ℂ = _
  rw [slot_pair,prod_inner_apply]
  simp

theorem row_cross_adjoint (y : F) :
    ContinuousLinearMap.adjoint rowCross y = toLp 2 ((y true).ofLp.1,(y false).ofLp.2) := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪y,oneSlot true (toLp 2 (x.ofLp.1,(0 : K))) +
    oneSlot false (toLp 2 ((0 : H),x.ofLp.2))⟫_ℂ = _
  rw [inner_add_right,slot_pair,slot_pair,prod_inner_apply,prod_inner_apply,prod_inner_apply]
  simp

omit [CompleteSpace H] [CompleteSpace K] in
theorem row_cross_column (x : H) :
    rowCross (firstColumn x) = (oneSlot true (firstColumn x) : F) := by
  change oneSlot true (firstColumn x) + oneSlot false (secondColumn (0 : K)) = (_ : F)
  rw [map_zero,map_zero,add_zero]
end
end Entropy
