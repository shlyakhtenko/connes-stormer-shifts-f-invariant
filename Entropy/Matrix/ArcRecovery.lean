import Entropy.Matrix.ArcExpansion
import Entropy.Matrix.ArcOperator
import Mathlib.Analysis.Normed.Group.Tannery

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S



variable (X : H →L[ℂ] H) (v w : H)


theorem arcRecovered :
    HasSum (fun n => ⟪w,arcMoment n • arcVector S X v n⟫_ℂ)
      ((Real.pi : ℂ) * ⟪w,X ((F^4) v)⟫_ℂ) := by
  let L := (innerSL ℂ w).comp (X.comp (ContinuousLinearMap.apply ℂ H v))
  have h := L.hasSum (arcOpGenerating S)
  have he : L (Real.pi • F^4) = (Real.pi : ℂ) * ⟪w,X ((F^4) v)⟫_ℂ := by
    rw [← Complex.coe_smul, map_smul, smul_eq_mul]
    rfl
  rw [he] at h
  refine h.congr_fun ?_
  intro n
  change ⟪w,arcMoment n • arcVector S X v n⟫_ℂ =
    ⟪w,X (arcMoment n • F ((D^n) ((F^4) v)))⟫_ℂ
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  rfl

theorem arcsine_recovery : arcsineRecovery S := by
  intro Y u z
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun s n => arcPair S Y u z n (cfc (arcMean n s) D))
    (g := fun n => ⟪z,arcMoment n • arcVector S Y u n⟫_ℂ)
    (((arcVector_sum S Y u).mul_left Real.pi).mul_left ‖z‖)
    (fun n => (innerSL ℂ z).continuous.continuousAt.tendsto.comp
      (arcStrong S n (arcVector S Y u n)))
    (arcGood.mono fun _ hs n => arcPairBound S Y u z n _ (arcOpBound S n hs.1 hs.2))
  rw [(arcRecovered S Y u z).tsum_eq] at ht
  exact ht.congr' (arcGood.mono fun s hs => (arcExpansion S Y u z hs.1 hs.2).tsum_eq)

end
end Entropy
