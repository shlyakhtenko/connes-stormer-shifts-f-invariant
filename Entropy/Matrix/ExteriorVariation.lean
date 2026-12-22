import Entropy.Matrix.UniformExterior
namespace Entropy
open MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
variable {G L : Type}
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

theorem exterior_event_bound (μ ν : Measure (Set G)) (F : Set G) (ε : ℝ)
    (ht : tailTests F μ ν ε) (B : Set (Set G)) (hb : MeasurableSet B) :
    |(μ.map (fun S => S \ F)).real B - (ν.map (fun S => S \ F)).real B| ≤ ε := by
  let E := (fun S : Set G => S \ F) ⁻¹' B
  have hE : MeasurableSet E := measurable_exterior F hb
  have h := ht (E.indicator (fun _ => 1)) (measurable_const.indicator hE)
    (fun S => by by_cases hs : S ∈ E <;> simp [hs]) (by
      intro S T he
      have hst : S \ F = T \ F := by
        ext x
        by_cases hx : x ∈ F
        · simp [hx]
        simp [hx,he x hx]
      have heq : S ∈ E ↔ T ∈ E := by
        change S \ F ∈ B ↔ T \ F ∈ B
        rw [hst]
      by_cases hs : S ∈ E
      · simp [hs,heq.mp hs]
      simp [hs,mt heq.mpr hs])
  rw [measureReal_def,measureReal_def,Measure.map_apply (measurable_exterior F) hb,
    Measure.map_apply (measurable_exterior F) hb]
  simpa only [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one,measureReal_def] using h

theorem uniformExterior.variation {f : ℕ → G} {η ξ : L}
    {localOp : ℕ → (L →L[ℂ] L) → Prop} (h : uniformExterior f η ξ localOp) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
    ∀ (Q : G → L →L[ℂ] L) (hc : ∀ a b, Commute (Q a) (Q b)),
      (∀ a v w, ⟪Q a v,w⟫_ℂ = ⟪v,Q a w⟫_ℂ) →
      (∀ a v, Q a (Q a v) = Q a v) →
      (∀ n, ∀ a ∉ initialSites f n, ∀ z, localOp n z → Commute z (Q a)) →
      ∀ μ ν : Measure (Set G),
      (∀ A, μ (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A η‖ ^ 2)) →
      (∀ A, ν (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A ξ‖ ^ 2)) →
      ∀ n, ∀ B : Set (Set G), MeasurableSet B →
      |(μ.map (fun S => S \ initialSites f n)).real B -
       (ν.map (fun S => S \ initialSites f n)).real B| ≤ ε n := by
  obtain ⟨ε,he,ht⟩ := h
  exact ⟨ε,he,fun Q hc hs hi hl μ ν hm hn n =>
    exterior_event_bound μ ν _ _ (ht Q hc hs hi hl μ ν hm hn n)⟩
end
end Entropy
