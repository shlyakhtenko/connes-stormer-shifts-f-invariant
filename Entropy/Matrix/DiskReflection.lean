import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Entropy
open scoped ComplexConjugate
open Complex Metric

theorem disk_reflection (f g : ℂ → ℂ)
    (hf : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ f z)
    (hg : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ g z)
    (he : ∀ z, ‖z‖ < 1 → z.re = 0 → f z = conj (g z))
    (z : ℂ) (hz : ‖z‖ < 1) : f z = conj (g (-conj z)) := by
  let U := ball (0 : ℂ) 1
  let h := conj ∘ (fun w => g (-w)) ∘ conj
  have ha : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact fun w hw => (hf w (by simpa [U] using hw)).differentiableWithinAt
  have hb : AnalyticOnNhd ℂ h U := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_conj_conj_iff.mpr
    exact (hg (-conj w) (by simpa [U] using hw)).comp (conj w) differentiableAt_id.neg
  have h₀ : (0 : ℂ) ∈ closure ({w | f w = h w} \ {0}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let r := min ε 1 / 2
    have hr : 0 < r := by unfold r; positivity
    have h₁ : r < 1 := by unfold r; linarith [min_le_right ε 1]
    have h₂ : r < ε := by unfold r; linarith [min_le_left ε 1]
    have hn : ‖(r : ℂ) * I‖ = r := by simp [abs_of_pos hr]
    refine ⟨(r : ℂ)*I,⟨?_,?_⟩,by rwa [dist_zero_left,hn]⟩
    · change f _ = conj (g (-conj _))
      rw [he _ (hn.trans_lt h₁) (by simp)]
      simp
    exact (show (r:ℂ)*I ≠ 0 from norm_pos_iff.mp (hn.symm ▸ hr))
  exact ha.eqOn_of_preconnected_of_mem_closure hb (convex_ball (0:ℂ) 1).isPreconnected
    (mem_ball_self one_pos) h₀ (show z ∈ U by simpa [U] using hz)

end Entropy
