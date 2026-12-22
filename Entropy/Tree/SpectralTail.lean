import Entropy.Tree.PolarizedIntegral

namespace Entropy
open MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem polarization_bound (L : H → ℝ) (hL : ∀ v, 0 ≤ L v ∧ L v ≤ ‖v‖ ^ 2)
    {η ξ u v : H} (he : ‖η‖ = 1) (hx : ‖ξ‖ = 1)
    {t : ℝ} (ht : 0 < t) (hu : ‖u‖ ≤ t) (hv : ‖v‖ ≤ t)
    (h : 4*t*L η + L ((t : ℂ) • η - u) + L ((t : ℂ) • ξ - v) =
         4*t*L ξ + L ((t : ℂ) • η + u) + L ((t : ℂ) • ξ + v)) :
    |L η - L ξ| ≤ 2*t := by
  have hb (x y : H) (h₁ : ‖x‖ = 1) (h₂ : ‖y‖ ≤ t) :
      L ((t : ℂ) • x + y) ≤ (t + t)^2 ∧ L ((t : ℂ) • x - y) ≤ (t + t)^2 := by
    have h₃ : ‖(t : ℂ) • x‖ = t := by rw [norm_smul,h₁,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ht]
    exact ⟨(hL _).2.trans (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans (add_le_add h₃.le h₂)) 2),
      (hL _).2.trans (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add h₃.le h₂)) 2)⟩
  obtain ⟨ha,hb'⟩ := hb η u he hu
  obtain ⟨hc,hd⟩ := hb ξ v hx hv
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ ht
  · nlinarith only [h,hb',hd,(hL ((t : ℂ) • η + u)).1,(hL ((t : ℂ) • ξ + v)).1]
  · nlinarith only [h,ha,hc,(hL ((t : ℂ) • η - u)).1,(hL ((t : ℂ) • ξ - v)).1]

theorem spectral_tail_test [Countable G] (Q : G → H →L[ℂ] H) (hc : ∀ a b, Commute (Q a) (Q b))
    (hs : ∀ a v w, ⟪Q a v,w⟫_ℂ = ⟪v,Q a w⟫_ℂ)
    (hi : ∀ a v, Q a (Q a v) = Q a v)
    (η ξ : H) (he : ‖η‖ = 1) (hx : ‖ξ‖ = 1)
    (ρ τ : Measure (Set G))
    (hρ : ∀ A, ρ (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A η‖ ^ 2))
    (hτ : ∀ A, τ (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A ξ‖ ^ 2))
    (F : Set G) (T : H →L[ℂ] H) (hT : ∀ a ∉ F, Commute T (Q a))
    {t : ℝ} (ht : 0 < t) (hu : ‖η - T ξ‖ ≤ t) (hv : ‖T.adjoint η - ξ‖ ≤ t) :
    tailTests F ρ τ (2*t) := by
  obtain ⟨μ,hμ,hm⟩ := vector_laws Q hc hs hi
  have e : μ η = ρ := inclusion_ext fun A => (hm η A).trans (hρ A).symm
  have d : μ ξ = τ := inclusion_ext fun A => (hm ξ A).trans (hτ A).symm
  rw [← e,← d]
  intro b hb h hext
  apply polarization_bound (fun v => ∫ S, b S ∂μ v) _ he hx ht hu hv
  · exact polarized_integral Q hc hs hi μ hm F T hT η ξ ht hb h hext
  intro v
  refine ⟨integral_nonneg (fun S => (h S).1),?_⟩
  have hu' : μ v Set.univ = ENNReal.ofReal (‖v‖^2) := by
    simpa [inclusionEvent,projFamilyProd_empty] using hm v ∅
  refine (integral_mono (test_integrable hb h _) (integrable_const (1 : ℝ)) (fun S => (h S).2)).trans ?_
  simp [integral_const,measureReal_def,hu']

end
end Entropy
