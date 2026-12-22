import Entropy.Matrix.EigenBound
import Entropy.Matrix.FactorCorner

namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}



theorem eigen_bracket {s : ℝ} {y : H →L[ℂ] H} (ht : 0 < t) (hs : 0 < s)
    (hx : stateEigen M ξ t x) (hy : stateEigen M ξ s y) :
    ‖(x*y-y*x) ξ‖ ≤ (‖y‖ / Real.sqrt s + ‖y‖)*‖x ξ‖ := by
  rw [ContinuousLinearMap.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (eigen_right_bound M ξ ht hs hx hy) (y.le_opNorm (x ξ)))

theorem eigen_bracket_approx {s : ℝ} {y b c : H →L[ℂ] H}
    (ht : 0 < t) (hs : 0 < s) (hx : stateEigen M ξ t x) (hy : stateEigen M ξ s y)
    (hb : stateEigen M ξ t b) (hc : stateEigen M ξ s c) (he : b*c = c*b) :
    ‖(x*y-y*x) ξ‖ ≤ (‖y‖ / Real.sqrt s + ‖y‖)*‖(x-b) ξ‖ +
      (‖b‖ / Real.sqrt t + ‖b‖)*‖(y-c) ξ‖ := by
  have e : x*y-y*x = ((x-b)*y-y*(x-b))-((y-c)*b-b*(y-c)) := by
    simp only [sub_mul,mul_sub,he]
    abel
  rw [e,ContinuousLinearMap.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add
    (eigen_bracket M ξ ht hs ((homogeneousSpace M ξ t).sub_mem hx hb) hy)
    (eigen_bracket M ξ hs ht ((homogeneousSpace M ξ s).sub_mem hy hc) hb))

def eigenDense (D : Set (H →L[ℂ] H)) (r : ℝ) :=
  ∀ z, stateEigen M ξ r z → ∀ ε : ℝ, 0 < ε →
    ∃ b ∈ D, stateEigen M ξ r b ∧ ‖(z-b) ξ‖ < ε

theorem eigen_small {D : Set (H →L[ℂ] H)} (hd : eigenDense M ξ D t)
    (hx : stateEigen M ξ t x) {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hC : 0 ≤ C) :
    ∃ b ∈ D, stateEigen M ξ t b ∧ C*‖(x-b) ξ‖ < ε/2 := by
  obtain ⟨b,hb,he,h⟩ := hd x hx (ε/2/(C+1)) (by positivity)
  have k := (lt_div_iff₀ (by positivity : 0 < C+1)).mp h
  refine ⟨b,hb,he,?_⟩
  nlinarith [norm_nonneg ((x-b) ξ)]

theorem asymptotic_eigen {s : ℝ} {y : H →L[ℂ] H} {J : Type} {l : Filter J}
    (σ : J → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hσ : ∀ i z, stateEigen M ξ s z → stateEigen M ξ s (σ i z))
    (hi : ∀ i z, ‖σ i z ξ‖ = ‖z ξ‖)
    {D : Set (H →L[ℂ] H)} (hd : eigenDense M ξ D t) (hd' : eigenDense M ξ D s)
    (hc : ∀ b ∈ D, ∀ c ∈ D, ∀ᶠ i in l, b*σ i c = σ i c*b)
    (ht : 0 < t) (hs : 0 < s) (hx : stateEigen M ξ t x) (hy : stateEigen M ξ s y) :
    Tendsto (fun i => ‖(x*σ i y-σ i y*x) ξ‖) l (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b,hb,h₁,h₂⟩ := eigen_small M ξ hd hx hε
    (show 0 ≤ ‖y‖ / Real.sqrt s + ‖y‖ by positivity)
  obtain ⟨c,hc',h₃,h₄⟩ := eigen_small M ξ hd' hy hε
    (show 0 ≤ ‖b‖ / Real.sqrt t + ‖b‖ by positivity)
  filter_upwards [hc b hb c hc'] with i he
  have e := eigen_bracket_approx M ξ ht hs hx (hσ i y hy) h₁ (hσ i c h₃) he
  rw [← map_sub,hi,StarAlgEquiv.norm_map] at e
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact e.trans_lt ((add_lt_add h₂ h₄).trans_eq (add_halves ε))

end
end Entropy
