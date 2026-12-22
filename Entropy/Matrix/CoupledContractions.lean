import Entropy.Matrix.LocalContractions
import Entropy.Matrix.ConjugationLimit

namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (M : VonNeumannAlgebra H) (ξ : H)
  (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L)
  (hφ : ∀ a, ⟪Ω,π a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ)
include hφ

theorem coupled_orbit_norm (a : M.toStarSubalgebra) : ‖π a Ω‖ = ‖a.val ξ‖ := by
  have h := hφ (star a * a)
  rw [map_mul,map_star] at h
  change ⟪Ω,star (π a) (π a Ω)⟫_ℂ = ⟪ξ,star a.val (a.val ξ)⟫_ℂ at h
  simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),h]

theorem coupled_conjugation (x u : M.toStarSubalgebra) {t : ℝ} (ht : 0 < t)
    (hx : stateEigen M ξ t x.val) (hu : u.val ∈ unitary (H →L[ℂ] H))
    (hc : u.val ∈ stateCentralizer M ξ)
    (B : ℕ → VonNeumannAlgebra H) (hb : ∀ n, B n ≤ stateCentralizer M ξ)
    (hmono : Monotone B)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ n, ∃ a ∈ B n, ‖(u.val - a) ξ‖ < ε)
    (localOp : ℕ → (L →L[ℂ] L) → Prop)
    (hm : ∀ n, ∀ a : M.toStarSubalgebra, a.val ∈ B n → ‖a.val‖ ≤ 1 →
      ∃ b : L →L[ℂ] L, ‖b‖ ≤ 1 ∧ Commute b (π x) ∧ b Ω = π (star a) Ω ∧
        localOp n (π a * b)) :
    ∃ T : ℕ → L →L[ℂ] L, (∀ n, ‖T n‖ ≤ 1) ∧ (∀ n, localOp n (T n)) ∧
      Tendsto (fun n => T n (π x Ω)) atTop (nhds (π (u*x*star u) Ω)) := by
  obtain ⟨w,hw,hn,hd⟩ := local_contraction_sequence M ξ hu u.property B hb hmono ha
  let a : ℕ → M.toStarSubalgebra := fun n =>
    ⟨w n,((stateCentralizer_iff M ξ _).mp (hb n (hw n))).1⟩
  choose b hbn hbc hbe hbl using fun n => hm n (a n) (hw n) (hn n)
  refine ⟨fun n => π (a n)*b n,?_,hbl,?_⟩
  · intro n
    exact (norm_mul_le _ _).trans (mul_le_one₀
      ((NonUnitalStarAlgHom.norm_apply_le π (a n)).trans (hn n)) (norm_nonneg _) (hbn n))
  have e (n : ℕ) : (π (a n)*b n) (π x Ω) = π (a n*x*star (a n)) Ω := by
    rw [ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (b n),
      (hbc n).eq,ContinuousLinearMap.mul_apply,hbe,map_mul,map_mul]
    rfl
  have hl := eigen_conjugation_limit M ξ hc ht hx w (fun n => hb n (hw n)) hn hd
  rw [tendsto_iff_norm_sub_tendsto_zero] at hl ⊢
  apply hl.congr
  intro n
  rw [e,← ContinuousLinearMap.sub_apply (π (a n*x*star (a n))),← map_sub,coupled_orbit_norm M ξ π Ω hφ]
  rfl

end
end Entropy
