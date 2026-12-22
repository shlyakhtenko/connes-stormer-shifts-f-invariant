import Entropy.Tree.MixedEvent
import Entropy.Tree.ProjectionProducts
import Entropy.Tree.ProjectionBounds

namespace Entropy
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (Q : G → H →L[ℂ] H) (hc : ∀ a b, Commute (Q a) (Q b))
  (hs : ∀ a v w, ⟪Q a v,w⟫_ℂ = ⟪v,Q a w⟫_ℂ)
  (hi : ∀ a v, Q a (Q a v) = Q a v)

include hs in
theorem comp_symmetric (a : G) (v w : H) :
    ⟪(1 - Q a) v,w⟫_ℂ = ⟪v,(1 - Q a) w⟫_ℂ := by
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_left,
    inner_sub_right,hs]

include hi in
theorem comp_idempotent (a : G) (v : H) :
    (1 - Q a) ((1 - Q a) v) = (1 - Q a) v := by
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub,hi,sub_self,sub_zero]

open Classical in
def testSites (V : Set G) (K F : Finset G) := F.filter fun a => a ∈ V ∧ a ∉ K

open Classical in
theorem testSites_mem (V : Set G) (K F : Finset G) (x : G) :
    x ∈ testSites V K F ↔ x ∈ F ∧ x ∈ V ∧ x ∉ K := Finset.mem_filter

theorem avoid_eq_mixed (V : Set G) (K F : Finset G) :
    (defectHit V K F)ᶜ = mixedEvent (testSites V K F) ∅ := by
  ext S
  simp [defectHit,mixedEvent,testSites_mem]

variable (μ : Measure (Set G)) (ξ : H)
  (he : ∀ A, μ (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A ξ‖ ^ 2))
include hs hi he

theorem avoidance_probability (V : Set G) (K F : Finset G) :
    μ (defectHit V K F)ᶜ = ENNReal.ofReal (‖avoidanceProd Q hc (testSites V K F) ξ‖ ^ 2) := by
  rw [avoid_eq_mixed,mixed_probability Q hc hs hi μ ξ he _ _ (by simp),projFamilyProd_empty]
  rfl

theorem hit_probability (V : Set G) (K F : Finset G) :
    μ (defectHit V K F) = ENNReal.ofReal (‖ξ - avoidanceProd Q hc (testSites V K F) ξ‖ ^ 2) := by
  let A := testSites V K F
  have h := measure_add_measure_compl (μ := μ) (mixed_measurable A ∅)
  rw [show mixedEvent A ∅ = (defectHit V K F)ᶜ from (avoid_eq_mixed V K F).symm,
    compl_compl,avoidance_probability Q hc hs hi μ ξ he] at h
  have hu : μ Set.univ = ENNReal.ofReal (‖ξ‖ ^ 2) := by
    simpa [inclusionEvent,projFamilyProd_empty] using he ∅
  rw [hu,projection_split_mass (avoidanceProd Q hc A) ξ
    (product_symmetric _ _ (comp_symmetric Q hs) A)
    (product_decreasing _ _ (comp_idempotent Q hi) (Finset.Subset.refl A))] at h
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp h

end
end Entropy
