import Entropy.Tree.HitLaw

namespace Entropy
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (Q : G → H →L[ℂ] H) (hc : ∀ a b, Commute (Q a) (Q b))
  (hs : ∀ a v w, ⟪Q a v,w⟫_ℂ = ⟪v,Q a w⟫_ℂ)
  (hi : ∀ a v, Q a (Q a v) = Q a v)
  (μ : Measure (Set G)) (ξ : H)
  (he : ∀ A, μ (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A ξ‖ ^ 2))
include hs hi he

omit [CompleteSpace H] in
theorem local_support_bound (V : Set G)
    (hd : Dense {v : H | ∃ K : Finset G, ∀ a ∈ V, a ∉ K → Q a v = 0}) :
    (⨅ K : Finset G, ⨆ F : Finset G, μ (defectHit V K F)) = 0 := by
  let D := fun K F => 1 - avoidanceProd Q hc (testSites V K F)
  apply finite_excitation_bound μ ξ V D
  · intro K F v
    let A := testSites V K F
    exact (projection_norm_le (avoidanceProd Q hc A) v
      (product_symmetric _ _ (comp_symmetric Q hs) A)
      (product_decreasing _ _ (comp_idempotent Q hi) (Finset.Subset.refl A))).2
  · exact hit_probability Q hc hs hi μ ξ he V
  apply hd.mono
  rintro v ⟨K,hK⟩
  refine ⟨K,fun F => ?_⟩
  change v - avoidanceProd Q hc (testSites V K F) v = 0
  apply sub_eq_zero.mpr
  symm
  apply product_fixes
  intro a ha
  obtain ⟨_,hV,hout⟩ := (testSites_mem V K F a).mp ha
  simp [hK a hV hout]

theorem cofinite_support_bound (K : Finset G) (p : H →L[ℂ] H)
    (hp : ∀ u w, ⟪p u,w⟫_ℂ = ⟪u,p w⟫_ℂ)
    (hm : ∀ z, (∀ a ∉ K, Q a z = 0) → p z = z) :
    (⨅ F : Finset G, μ (defectHit Set.univ K F)ᶜ) ≤ ENNReal.ofReal (‖p ξ‖ ^ 2) := by
  let A := testSites Set.univ K
  let P := fun F => avoidanceProd Q hc (A F)
  apply decreasing_projection_bound μ ξ K P p _ _ _ hp _ (avoidance_probability Q hc hs hi μ ξ he _ _)
  · intro F v
    exact (projection_norm_le (P F) v (product_symmetric _ _ (comp_symmetric Q hs) (A F))
      (product_decreasing _ _ (comp_idempotent Q hi) (Finset.Subset.refl (A F)))).1
  · exact fun F => product_symmetric _ _ (comp_symmetric Q hs) (A F)
  · intro F E h
    have hsub : A F ⊆ A E := by
      intro a ha
      obtain ⟨ha,hv,hk⟩ := (testSites_mem _ _ _ _).mp ha
      exact (testSites_mem _ _ _ _).mpr ⟨h ha,hv,hk⟩
    exact product_decreasing _ _ (comp_idempotent Q hi) hsub
  intro z hz
  apply hm
  intro a ha
  have e := product_fixed_at _ (complement_commute Q hc) (comp_idempotent Q hi)
    (A {a}) z a ((testSites_mem _ _ _ _).mpr ⟨Finset.mem_singleton_self _,Set.mem_univ _,ha⟩)
  change (1 - Q a) (P {a} z) = P {a} z at e
  rw [hz,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply] at e
  exact sub_eq_self.mp e

end
end Entropy
