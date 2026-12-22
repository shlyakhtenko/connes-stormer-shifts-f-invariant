import Entropy.Matrix.ModularContraction
import Entropy.Matrix.BoundedModularInvariance

namespace Entropy
noncomputable section
open WithLp ClosedSubmodule Complex
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1000000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem cfc_intertwine_compact (A : H →L[ℂ] H) (B : K →L[ℂ] K) (J : H →L[ℂ] K)
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hj : ∀ x, B (J x) = J (A x)) {s : Set ℝ} [CompactSpace s]
    (hs : spectrum ℝ A ⊆ s) (ht : spectrum ℝ B ⊆ s) (f : C(s,ℝ)) (x : H) :
    cfcHomSuperset hb ht f (J x) = J (cfcHomSuperset ha hs f x) := by
  refine ContinuousMap.induction_on_of_compact
    (p := fun g => ∀ y : H, cfcHomSuperset hb ht g (J y) = J (cfcHomSuperset ha hs g y))
    (fun r y => ?_) (fun y => ?_) (fun y => ?_) (fun g k hg hk y => ?_)
    (fun g k hg hk y => ?_) (fun g h y => ?_) f x
  · change cfcHomSuperset hb ht (algebraMap ℝ C(s,ℝ) r) (J y) =
      J (cfcHomSuperset ha hs (algebraMap ℝ C(s,ℝ) r) y)
    simp only [map_one, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ← Complex.coe_smul, map_smul]
  · simpa only [cfcHomSuperset_id] using hj y
  · simp only [map_star, cfcHomSuperset_id, ha.star_eq, hb.star_eq, hj]
  · simp only [map_add, ContinuousLinearMap.add_apply, hg, hk]
  · simp only [map_mul, ContinuousLinearMap.mul_apply, hg, hk]
  · exact (isClosed_eq
      (show Continuous (fun k => cfcHomSuperset hb ht k (J y)) from
        (cfcHomSuperset_continuous hb ht).clm_apply continuous_const)
      (J.continuous.comp ((cfcHomSuperset_continuous ha hs).clm_apply (continuous_const (y := y)))))
      |>.mem_of_frequently_of_tendsto (h.mono fun _ hk => hk y) Filter.tendsto_id

theorem cfc_intertwine_on (A : H →L[ℂ] H) (B : K →L[ℂ] K) (J : H →L[ℂ] K)
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hj : ∀ x, B (J x) = J (A x)) {s : Set ℝ} [CompactSpace s]
    (hs : spectrum ℝ A ⊆ s) (ht : spectrum ℝ B ⊆ s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) (x : H) :
    cfc f B (J x) = J (cfc f A x) := by
  simpa only [cfcHomSuperset_apply, cfc_apply f A ha (hf.mono hs),
    cfc_apply f B hb (hf.mono ht)] using
    cfc_intertwine_compact A B J ha hb hj hs ht ⟨_,hf.restrict⟩ x

end
end Entropy
