import Entropy.Matrix.MirrorAverage
import Entropy.Matrix.FactorCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

theorem corner_support
    (hf : ∀ a ∈ M, a ∈ M.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    {p : H →L[ℂ] H} (hp : p ∈ M) (hs : star p = p)
    (hc : ∀ a ∈ M, ∃ b ∈ B, p*a*p = p*b)
    (hx : x ≠ 0) (hr : x*p = x) (hm : star x*x ∈ M)
    (hb : x ∈ B.commutant) : ∃ c : ℂ, star x*x = c • p := by
  have hn : p ≠ 0 := by
    intro h
    rw [h,mul_zero] at hr
    exact hx hr.symm
  have hl := congrArg star hr
  rw [star_mul,hs] at hl
  let y := star x*x
  have h₁ : p*y = y := by unfold y; rw [← mul_assoc,hl]
  have h₂ : y*p = y := by unfold y; rw [mul_assoc,hr]
  have hy : y ∈ B.commutant := B.commutant.mul_mem (B.commutant.toStarSubalgebra.star_mem' hb) hb
  apply factor_corner M hf hp hn hm
  intro a ha
  obtain ⟨b,hb',he⟩ := hc a ha
  change y*a*p = p*a*y
  calc
    y*a*p = y*(p*a*p) := by simp only [← mul_assoc,h₂]
    _ = y*b := by rw [he,← mul_assoc,h₂]
    _ = b*y := (mem_commutant_iff.mp hy b hb').symm
    _ = p*(b*y) := by rw [mem_commutant_iff.mp hy b hb',← mul_assoc,h₁]
    _ = p*a*y := by rw [← mul_assoc,← he,mul_assoc (p*a),h₁]

theorem normalize_corner {p q : H →L[ℂ] H}
    (hp : star p = p) (hpp : p*p = p) (hx : x ≠ 0) (hr : x*p = x) (hl : q*x = x)
    {c d : ℂ} (hc : star x*x = c • p) (hd : x*star x = d • q) :
    ∃ r : ℝ, star ((r:ℂ) • x) * ((r:ℂ) • x) = p ∧
      ((r:ℂ) • x) * star ((r:ℂ) • x) = q := by
  have he : d • x = c • x := by
    calc
      d • x = d • (q*x) := by rw [hl]
      _ = x * (star x*x) := by rw [← smul_mul_assoc,← hd,mul_assoc]
      _ = c • x := by rw [hc,mul_smul_comm,hr]
  have heq : d = c := (smul_left_injective ℂ hx) he
  subst d
  obtain ⟨u,hu⟩ : ∃ u, x u ≠ 0 := by
    by_contra! h
    exact hx (ContinuousLinearMap.ext h)
  have hn (a : H →L[ℂ] H) : ⟪u,(star a*a) u⟫_ℂ = (‖a u‖ : ℂ)^2 := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    rfl
  have h₁ := hn p
  rw [hp,hpp] at h₁
  have h₂ := hn x
  rw [hc,ContinuousLinearMap.smul_apply,inner_smul_right,h₁] at h₂
  let r := ‖p u‖ / ‖x u‖
  have hs : (r:ℂ) * (r:ℂ) * c = 1 := by
    have hz : (‖x u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hu)
    unfold r
    rw [Complex.ofReal_div,← sq,div_pow,div_mul_eq_mul_div,mul_comm _ c,h₂,div_self (pow_ne_zero _ hz)]
  refine ⟨r,?_,?_⟩ <;>
    simp only [star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,
      hc,hd,smul_smul,← mul_assoc,hs,one_smul]

end
end Entropy
