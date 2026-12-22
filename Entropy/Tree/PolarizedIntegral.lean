import Entropy.Tree.VectorLaws
import Entropy.Tree.Polarization
import Entropy.Tree.TailBound

namespace Entropy
open MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem test_integrable {b : Set G → ℝ} (hb : Measurable b) (h : ∀ S, 0 ≤ b S ∧ b S ≤ 1)
    (μ : Measure (Set G)) [IsFiniteMeasure μ] : Integrable b μ := by
  apply Integrable.of_bound hb.aestronglyMeasurable 1
  exact Eventually.of_forall fun S => by rw [Real.norm_eq_abs,abs_of_nonneg (h S).1]; exact (h S).2

theorem exterior_integral (F : Set G) {b : Set G → ℝ} (hb : Measurable b)
    (ht : ∀ S U : Set G, (∀ x ∉ F, x ∈ S ↔ x ∈ U) → b S = b U)
    {μ ν : Measure (Set G)} [IsFiniteMeasure μ]
    (h : ∀ A : Finset G, (∀ x ∈ A, x ∉ F) → μ (inclusionEvent A) = ν (inclusionEvent A)) :
    (∫ S, b S ∂μ) = ∫ S, b S ∂ν := by
  have e (ρ : Measure (Set G)) : (∫ S, b S ∂ρ.map (fun S => S \ F)) = ∫ S, b S ∂ρ := by
    rw [integral_map (measurable_exterior F).aemeasurable hb.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun S => ht _ _ fun x hx => by simp [hx])
  rw [← e μ,← e ν,exterior_ext F h]

theorem weighted_finite (c : ℝ) (μ : Measure (Set G)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) := by
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem polarized_integral (Q : G → H →L[ℂ] H) (hc : ∀ a b, Commute (Q a) (Q b))
    (hs : ∀ a v w, ⟪Q a v,w⟫_ℂ = ⟪v,Q a w⟫_ℂ)
    (hi : ∀ a v, Q a (Q a v) = Q a v)
    (μ : H → Measure (Set G)) [∀ v, IsFiniteMeasure (μ v)]
    (hm : ∀ v A, μ v (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A v‖ ^ 2))
    (F : Set G) (T : H →L[ℂ] H) (hT : ∀ a ∉ F, Commute T (Q a))
    (η ξ : H) {t : ℝ} (ht : 0 < t)
    {b : Set G → ℝ} (hb : Measurable b) (h : ∀ S, 0 ≤ b S ∧ b S ≤ 1)
    (he : ∀ S U : Set G, (∀ x ∉ F, x ∈ S ↔ x ∈ U) → b S = b U) :
    let L := fun v => ∫ S, b S ∂μ v
    4*t*L η + L ((t : ℂ) • η - (η - T ξ)) + L ((t : ℂ) • ξ - (T.adjoint η - ξ)) =
    4*t*L ξ + L ((t : ℂ) • η + (η - T ξ)) + L ((t : ℂ) • ξ + (T.adjoint η - ξ)) := by
  let c := ENNReal.ofReal (4*t)
  haveI hf (v : H) : IsFiniteMeasure (c • μ v) := weighted_finite _ _
  let ρ := c • μ η + μ ((t : ℂ) • η - (η - T ξ)) + μ ((t : ℂ) • ξ - (T.adjoint η - ξ))
  let ν := c • μ ξ + μ ((t : ℂ) • η + (η - T ξ)) + μ ((t : ℂ) • ξ + (T.adjoint η - ξ))
  have eq : (∫ S, b S ∂ρ) = ∫ S, b S ∂ν := by
    apply exterior_integral F hb he
    intro A ha
    have hcomm : Commute T (projFamilyProd Q hc A) :=
      Finset.noncommProd_commute A Q (fun x _ y _ _ => hc x y) T fun a h => hT a (ha a h)
    have k := tail_polarization _ T (product_symmetric Q hc hs A)
      (product_decreasing Q hc hi (Finset.Subset.refl A)) hcomm.symm t η ξ
    have ez (x y z : H) : ENNReal.ofReal (4*t*‖x‖^2 + ‖y‖^2 + ‖z‖^2) =
        c * ENNReal.ofReal (‖x‖^2) + ENNReal.ofReal (‖y‖^2) + ENNReal.ofReal (‖z‖^2) := by
      rw [ENNReal.ofReal_add (by positivity) (sq_nonneg _),
        ENNReal.ofReal_add (by positivity) (sq_nonneg _),ENNReal.ofReal_mul (by positivity)]
    simp only [ρ,ν,Measure.add_apply,Measure.smul_apply,smul_eq_mul,hm]
    simpa only [ez] using congrArg ENNReal.ofReal k
  simp only [ρ,ν,integral_add_measure (test_integrable hb h _) (test_integrable hb h _),
    integral_smul_measure,c,ENNReal.toReal_ofReal (show 0 ≤ 4*t by positivity),smul_eq_mul] at eq
  exact eq

end
end Entropy
