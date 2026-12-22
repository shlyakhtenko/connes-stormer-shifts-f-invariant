import Entropy.Tree.ProjectionLaw

namespace Entropy
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem vector_laws [Countable G] (Q : G → H →L[ℂ] H) (hc : ∀ a b, Commute (Q a) (Q b))
    (hs : ∀ a v w, ⟪Q a v,w⟫_ℂ = ⟪v,Q a w⟫_ℂ)
    (hi : ∀ a v, Q a (Q a v) = Q a v) :
    ∃ μ : H → Measure (Set G), (∀ v, IsFiniteMeasure (μ v)) ∧
      ∀ v A, μ v (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A v‖ ^ 2) := by
  classical
  suffices h : ∀ v : H, ∃ ν : Measure (Set G),
      ∀ A, ν (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A v‖ ^ 2) by
    choose μ hμ using h
    refine ⟨μ,fun v => ⟨?_⟩,hμ⟩
    rw [show Set.univ = inclusionEvent (∅ : Finset G) by simp [inclusionEvent],hμ]
    exact ENNReal.ofReal_lt_top
  intro v
  by_cases hv : v = 0
  · exact ⟨0,fun A => by simp [hv]⟩
  have hp := norm_pos_iff.mpr hv
  let u := (‖v‖ : ℂ)⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hp.ne']
  obtain ⟨ρ,_,he⟩ := projection_law Q hc u hu hs hi
  refine ⟨ENNReal.ofReal (‖v‖^2) • ρ,fun A => ?_⟩
  rw [Measure.smul_apply,smul_eq_mul,he,← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
  have e : ‖v‖ * ‖projFamilyProd Q hc A u‖ = ‖projFamilyProd Q hc A v‖ := by
    simp [u,map_smul,norm_smul,hp.ne']
  rw [e]

theorem measurable_exterior (F : Set G) : Measurable (fun S : Set G => S \ F) := by
  apply measurable_set_iff.mpr
  intro x
  apply measurableSet_setOf.mp
  by_cases hx : x ∈ F
  · simp [hx]
  simpa [hx] using (measurableSet_mem x)

theorem exterior_ext (F : Set G) {μ ν : Measure (Set G)} [IsFiniteMeasure μ]
    (h : ∀ A : Finset G, (∀ x ∈ A, x ∉ F) → μ (inclusionEvent A) = ν (inclusionEvent A)) :
    μ.map (fun S => S \ F) = ν.map (fun S => S \ F) := by
  apply inclusion_ext
  intro A
  rw [Measure.map_apply (measurable_exterior F) (inclusion_measurable A),
    Measure.map_apply (measurable_exterior F) (inclusion_measurable A)]
  by_cases ha : ∀ x ∈ A, x ∉ F
  · have e : (fun S : Set G => S \ F) ⁻¹' inclusionEvent A = inclusionEvent A := by
      ext S
      simp only [Set.mem_preimage,inclusionEvent,Set.mem_setOf_eq]
      exact ⟨fun k x hx => (k x hx).1,fun k x hx => ⟨k x hx,ha x hx⟩⟩
    rw [e,h A ha]
  have e : (fun S : Set G => S \ F) ⁻¹' inclusionEvent A = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro S hS
    exact ha (fun x hx => (hS x hx).2)
  simp [e]

end
end Entropy
