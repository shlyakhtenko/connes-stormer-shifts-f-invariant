import Entropy.Matrix.PolarOperator
import Entropy.Matrix.EigenBound

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

theorem square_root_mem {a : H →L[ℂ] H} (ha : a ∈ M) (hp : 0 ≤ a) :
    CFC.sqrt a ∈ M := by
  rw [CFC.sqrt_eq_real_sqrt a hp]
  exact (commutant_commutant M).le (mem_commutant_iff.mpr fun b hb =>
    ((show Commute a b from mem_commutant_iff.mp hb a ha).cfcₙ_real Real.sqrt).symm.eq)

theorem polar_local_bound {u a : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (huM : u ∈ M) (B : VonNeumannAlgebra H) (hb : B ≤ stateCentralizer M ξ)
    (ha : a ∈ B) : ∃ w ∈ B, ‖w‖ ≤ 1 ∧ ‖(u - w) ξ‖ ≤ 2 * ‖(u - a) ξ‖ := by
  obtain ⟨w,hw,he,hp,hi⟩ := polar_operator B a ha
  have hn : ‖w‖ ≤ 1 := by
    have hπ : IsStarProjection (star w * w) := by
      constructor
      · exact (show star w * w * (star w * w) = star w * w by rw [mul_assoc,hi])
      · exact (show star (star w * w) = star w * w by rw [star_mul,star_star])
    have h := IsStarProjection.norm_le _ hπ
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  let r := CFC.abs a
  let z := CFC.sqrt r
  have hr : r ∈ B := absolute_mem B a ha
  have hz : z ∈ B := square_root_mem B hr (CFC.abs_nonneg a)
  have hz' : star z = z := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg r)).star_eq
  have hzz : z*z = r := CFC.sqrt_mul_sqrt_self r (CFC.abs_nonneg a)
  have hs : star w * a = r := by
    have e : star w * (w*r) = r := by
      rw [← mul_assoc,hp,sub_mul,one_mul]
      have hh : star r = r := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg a)).star_eq
      rw [(regular_domain hh).2.1,sub_zero]
    rwa [show w*r = a from he] at e
  have hwm := ((stateCentralizer_iff M ξ w).mp (hb hw)).1
  obtain ⟨hzm,ht⟩ := (stateCentralizer_iff M ξ z).mp (hb hz)
  have e : ⟪u ξ,a ξ⟫_ℂ = ⟪u (z ξ),w (z ξ)⟫_ℂ := by
    have h := ht (star u*w*z) (M.mul_mem (M.mul_mem (M.toStarSubalgebra.star_mem' huM) hwm) hzm)
    rw [← ContinuousLinearMap.mul_apply z,← ContinuousLinearMap.mul_apply (star u*w*z),
      mul_assoc (star u*w) z z,hzz,mul_assoc (star u) w r,he] at h
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at h
    rw [← show ⟪ξ,z (u.adjoint (w (z ξ)))⟫_ℂ = ⟪u (z ξ),w (z ξ)⟫_ℂ by
      rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,hz',
        ContinuousLinearMap.adjoint_inner_right]]
    exact h.symm
  have e' : ⟪w ξ,a ξ⟫_ℂ = ⟪z ξ,z ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply,hs,← hzz,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,hz']
  have hnorm (x : H) : ‖w x‖ ≤ ‖x‖ :=
    (w.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  have hu' (x : H) : ‖u x‖ = ‖x‖ := Unitary.norm_map ⟨u,hu⟩ x
  have hle : Complex.re ⟪u ξ,a ξ⟫_ℂ ≤ Complex.re ⟪w ξ,a ξ⟫_ℂ := by
    rw [e,e']
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hu',show Complex.re ⟪z ξ,z ξ⟫_ℂ = ‖z ξ‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,sq]
    exact mul_le_mul_of_nonneg_left (hnorm _) (norm_nonneg _)
  have hd : ‖w ξ - a ξ‖ ≤ ‖u ξ - a ξ‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),hu']
    change RCLike.re ⟪u ξ,a ξ⟫_ℂ ≤ RCLike.re ⟪w ξ,a ξ⟫_ℂ at hle
    nlinarith [hnorm ξ,norm_nonneg (w ξ)]
  refine ⟨w,hw,hn,?_⟩
  simp only [ContinuousLinearMap.sub_apply]
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub (u ξ) (a ξ) (w ξ)).trans
    (add_le_add le_rfl ((norm_sub_rev _ _).le.trans hd))

end
end Entropy
