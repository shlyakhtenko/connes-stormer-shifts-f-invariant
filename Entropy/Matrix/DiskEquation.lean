import Entropy.Matrix.OffsetDisk

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S
local notation "C" => tomitaDifference S

def polarMirror (X : H →L[ℂ] H) : H →L[ℂ] H where
  toFun v := polarJ S (X (polarJ S v))
  map_add' := by intros; simp
  map_smul' := by intros; simp
  cont := by
    have h := anti_continuous _ (polar_anti S)
    fun_prop

theorem disk_equation (z : ℂ) (b x : H →L[ℂ] H)
    (he : ∀ v : H, (2 : ℂ) • C (b (C v)) =
      (1-z) • tomitaComplement S (x (tomitaSum S v)) +
      (1+z) • tomitaSum S (x (tomitaComplement S v))) (v : H) :
    diskDen S z (x v) - diskNum S z (x (D v)) = F (polarMirror S b (F v)) := by
  have hm : F (polarMirror S b (F v)) = C (b (C v)) := by
    change F (polarJ S (b (polarJ S (F v)))) = _
    have hh (u : H) : polarJ S (F u) = C u := (bounded_polar S).choose_spec.2.2.1 u
    rw [polar_absolute_commutes,hh,hh]
  rw [hm]
  apply smul_right_injective H (show (2:ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [he]
  simp only [diskDen,diskNum,tomitaOffset,tomitaComplement,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    map_add,map_sub]
  module

theorem disk_iterate_step {z : ℂ} (hz : ‖z‖ < 1) (Y x : H →L[ℂ] H)
    (he : ∀ v, diskDen S z (x v) - diskNum S z (x (D v)) = Y v) (v : H) :
    x v = diskInv S z (Y v) + diskMap S z (x (D v)) := by
  have hcomm : Commute (diskDen S z) (diskNum S z) := by
    unfold diskDen diskNum
    exact (Commute.one_left _).add_left
      (((Commute.refl D).add_right ((Commute.one_right _).smul_right z)).smul_left z)
  have hinj : Function.Injective (diskDen S z) := by
    have hl : Function.LeftInverse (diskInv S z) (diskDen S z) :=
      fun u => DFunLike.congr_fun (Ring.inverse_mul_cancel _ (disk_unit S hz)) u
    exact hl.injective
  apply hinj
  rw [map_add,disk_cancel S hz,diskMap,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply (diskDen S z) (diskNum S z),hcomm.eq,
    ContinuousLinearMap.mul_apply,disk_cancel S hz]
  exact sub_eq_iff_eq_add.mp (he v)

end
end Entropy
