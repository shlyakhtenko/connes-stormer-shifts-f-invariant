import Entropy.Matrix.OrbitAverage

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}


theorem eigen_corner (hx : stateEigen M ξ t x) {p q : H →L[ℂ] H}
    (hp : p ∈ stateCentralizer M ξ) (hq : q ∈ stateCentralizer M ξ) :
    stateEigen M ξ t (p*x*q) := by
  obtain ⟨hp',hu⟩ := (stateCentralizer_iff M ξ p).mp hp
  obtain ⟨hq',hv⟩ := (stateCentralizer_iff M ξ q).mp hq
  refine ⟨M.mul_mem (M.mul_mem hp' hx.1) hq',fun y hy => ?_⟩
  calc
    vecForm ξ (p*x*q*y) = vecForm ξ (p*(x*(q*y))) := by simp only [mul_assoc]
    _ = vecForm ξ (x*(q*y)*p) := hu _ (M.mul_mem hx.1 (M.mul_mem hq' hy))
    _ = (t:ℂ) * vecForm ξ (q*y*p*x) := by
      rw [mul_assoc x,hx.2 _ (M.mul_mem (M.mul_mem hq' hy) hp')]
    _ = (t:ℂ) * vecForm ξ (y*(p*x)*q) := by
      rw [mul_assoc q,mul_assoc q,mul_assoc y]
      exact congrArg ((t:ℂ) * ·) (hv _ (M.mul_mem hy (M.mul_mem hp' hx.1)))
    _ = _ := by simp only [mul_assoc]

theorem eigen_combination (hx : stateEigen M ξ t x) {y : H →L[ℂ] H}
    (hy : stateEigen M ξ t y) (a b : ℝ) : stateEigen M ξ t (a • x + b • y) := by
  rw [← Complex.coe_smul,← Complex.coe_smul b]
  refine ⟨M.add_mem (M.toStarSubalgebra.smul_mem hx.1 _)
    (M.toStarSubalgebra.smul_mem hy.1 _),fun z hz => ?_⟩
  rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    map_add,map_add,map_smul,map_smul,map_smul,map_smul,hx.2 z hz,hy.2 z hz]
  simp only [smul_eq_mul]
  ring

theorem coefficient_average [Nontrivial H]
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0) (hb : B ≤ stateCentralizer M ξ)
    (hx : stateEigen M ξ t x) (w : H) (hw : ⟪x ξ,w⟫_ℂ ≠ 0)
    (hm : ∀ u ∈ B, u ∈ unitary (H →L[ℂ] H) →
      ∀ a ∈ M, ⟪(u*a*star u) ξ,w⟫_ℂ = ⟪a ξ,w⟫_ℂ) :
    ∃ z, stateEigen M ξ t z ∧ z ≠ 0 ∧ z ∈ B.commutant := by
  let c := ⟪x ξ,w⟫_ℂ
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr hw
  let S := {a : H →L[ℂ] H | stateEigen M ξ t a ∧ ‖a‖ ≤ ‖x‖ ∧ ⟪a ξ,w⟫_ℂ = c}
  refine eigen_average M B ξ t hsep hb S ⟨x,hx,le_rfl,rfl⟩ ?_ ‖x‖
    (‖c‖ / (‖w‖ + 1)) (norm_nonneg _) (by positivity) ?_ ?_
  · rintro a ⟨ha,ha',hA⟩ b ⟨hb₁,hb',hB⟩ r s hr hs he
    refine ⟨eigen_combination M ξ ha hb₁ r s,?_,?_⟩
    · calc
        _ ≤ _ := norm_add_le _ _
        _ = r * ‖a‖ + s * ‖b‖ := by
          rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs]
        _ ≤ r * ‖x‖ + s * ‖x‖ := by gcongr
        _ = _ := by rw [← add_mul,he,one_mul]
    · rw [← Complex.coe_smul,← Complex.coe_smul s,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_add_left,
        inner_smul_left,inner_smul_left,hA,hB,Complex.conj_ofReal,Complex.conj_ofReal,
        ← add_mul,← Complex.ofReal_add,he,Complex.ofReal_one,one_mul]
  · rintro a ⟨ha,hn,he⟩
    refine ⟨ha,hn,(div_le_iff₀ (by positivity : 0 < ‖w‖ + 1)).mpr ?_⟩
    rw [← he,mul_add,mul_one]
    exact (norm_inner_le_norm _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  rintro u hu hU a ⟨ha,hn,he⟩
  have hs := B.toStarSubalgebra.star_mem' hu
  refine ⟨eigen_corner M ξ ha (hb hu) (hb hs),?_,?_⟩
  · have h := (norm_mul_le (u*a) (star u)).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le u a) (norm_nonneg _))
    rw [norm_star,CStarRing.norm_of_mem_unitary hU,one_mul,mul_one] at h
    exact h.trans hn
  exact (hm u hu hU a ha.1).trans he

theorem mirror_average [Nontrivial H]
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0) (hb : B ≤ stateCentralizer M ξ)
    (hx : stateEigen M ξ t x) (w : H) (hw : ⟪x ξ,w⟫_ℂ ≠ 0)
    (hm : ∀ u ∈ B, u ∈ unitary (H →L[ℂ] H) →
      ∃ b ∈ M.commutant, b ∈ unitary (H →L[ℂ] H) ∧ u ξ = b ξ ∧ u w = b w) :
    ∃ z, stateEigen M ξ t z ∧ z ≠ 0 ∧ z ∈ B.commutant := by
  apply coefficient_average M B ξ hsep hb hx w hw
  intro u hu hU a ha
  have hs := B.toStarSubalgebra.star_mem' hu
  obtain ⟨b,hb',hB,hξ,hw'⟩ := hm (star u) hs ⟨by rw [star_star,hU.2],by rw [star_star,hU.1]⟩
  rw [mul_assoc,ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,hξ,hw',
    ← ContinuousLinearMap.mul_apply,(mem_commutant_iff.mp hb' a ha),
    ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.mul_apply,hB.1,
    ContinuousLinearMap.one_apply]

end
end Entropy
