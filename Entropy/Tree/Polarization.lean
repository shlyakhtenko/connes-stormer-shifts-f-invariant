import Entropy.Tree.ProjectionProducts

namespace Entropy
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem real_polarization (P : H →L[ℂ] H)
    (hs : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ) (hi : ∀ u, P (P u) = P u)
    (t : ℝ) (u v : H) :
    ‖P ((t : ℂ) • u + v)‖ ^ 2 - ‖P ((t : ℂ) • u - v)‖ ^ 2 =
      4*t*Complex.re ⟪u,P v⟫_ℂ := by
  have e : RCLike.re ⟪(t : ℂ) • P u,P v⟫_ℂ = t * Complex.re ⟪u,P v⟫_ℂ := by
    rw [inner_smul_left,hs,hi]
    change Complex.re _ = _
    simp
  rw [map_add,map_sub,map_smul,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),e]
  ring

theorem tail_polarization (P T : H →L[ℂ] H)
    (hs : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ) (hi : ∀ u, P (P u) = P u)
    (hc : Commute P T) (t : ℝ) (η ξ : H) :
    4*t*‖P η‖ ^ 2 + ‖P ((t : ℂ) • η - (η - T ξ))‖ ^ 2 + ‖P ((t : ℂ) • ξ - (T.adjoint η - ξ))‖ ^ 2 =
    4*t*‖P ξ‖ ^ 2 + ‖P ((t : ℂ) • η + (η - T ξ))‖ ^ 2 + ‖P ((t : ℂ) • ξ + (T.adjoint η - ξ))‖ ^ 2 := by
  have e (v : H) : Complex.re ⟪v,P v⟫_ℂ = ‖P v‖ ^ 2 := by
    rw [← show ⟪P v,P v⟫_ℂ = ⟪v,P v⟫_ℂ by rw [hs,hi]]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (P v)
  have he : ⟪η,P (η - T ξ)⟫_ℂ + ⟪T.adjoint η - ξ,P ξ⟫_ℂ = ⟪η,P η⟫_ℂ - ⟪ξ,P ξ⟫_ℂ := by
    rw [map_sub,inner_sub_right,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
      show P (T ξ) = T (P ξ) from DFunLike.congr_fun hc.eq ξ]
    abel
  have h := congrArg Complex.re he
  rw [Complex.add_re,Complex.sub_re,e,e,← hs (T.adjoint η - ξ),← inner_conj_symm (P (T.adjoint η - ξ)) ξ,
    Complex.conj_re] at h
  linarith only [congrArg (fun r : ℝ => 4*t*r) h,
    real_polarization P hs hi t η (η - T ξ),real_polarization P hs hi t ξ (T.adjoint η - ξ)]

end
end Entropy
