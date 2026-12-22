import Entropy.Matrix.PolarApproximation
import Entropy.Matrix.StrongPair

namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

theorem central_as_eigen {u : H →L[ℂ] H} :
    u ∈ stateCentralizer M ξ ↔ stateEigen M ξ 1 u := by
  rw [stateCentralizer_iff]
  simp only [stateEigen,Complex.ofReal_one,one_mul]
  rfl

theorem eigen_conjugation_limit {u x : H →L[ℂ] H} {t : ℝ}
    (hu : u ∈ stateCentralizer M ξ) (ht : 0 < t) (hx : stateEigen M ξ t x)
    (w : ℕ → H →L[ℂ] H) (hw : ∀ n, w n ∈ stateCentralizer M ξ)
    (hb : ∀ n, ‖w n‖ ≤ 1) (hd : Tendsto (fun n => ‖(u - w n) ξ‖) atTop (nhds 0)) :
    Tendsto (fun n => (w n*x*star (w n)) ξ) atTop (nhds ((u*x*star u) ξ)) := by
  have hy : stateEigen M ξ t (x*star u) := by
    simpa only [mul_one] using eigen_multiply M ξ hx ((central_as_eigen M ξ).mp
      ((stateCentralizer M ξ).toStarSubalgebra.star_mem' hu))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    _ (show Tendsto (fun n => (‖x*star u‖ / Real.sqrt t + ‖x‖) * ‖(u-w n) ξ‖) atTop
      (nhds 0) by simpa using hd.const_mul (‖x*star u‖ / Real.sqrt t + ‖x‖))
  intro n
  have hv := (stateCentralizer M ξ).toStarSubalgebra.sub_mem hu (hw n)
  have h₁ := eigen_right_bound M ξ zero_lt_one ht ((central_as_eigen M ξ).mp hv) hy
  have h₂ : ‖(w n*x*star (u-w n)) ξ‖ ≤ ‖x‖*‖(u-w n) ξ‖ := by
    apply ((w n*x).le_opNorm (star (u-w n) ξ)).trans
    rw [central_norm M ξ hv]
    exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb n))) (norm_nonneg _)
  have e : u*x*star u - w n*x*star (w n) =
      (u-w n)*(x*star u) + w n*x*star (u-w n) := by
    rw [star_sub,sub_mul,mul_sub,← mul_assoc,← mul_assoc]
    abel
  rw [norm_sub_rev,← ContinuousLinearMap.sub_apply,e,ContinuousLinearMap.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end
end Entropy
