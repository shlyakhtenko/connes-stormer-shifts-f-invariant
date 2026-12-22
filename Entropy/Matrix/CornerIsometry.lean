import Entropy.Matrix.NormalizeCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem compress_nonzero {I : Type} [Fintype I] (p : I → H →L[ℂ] H)
    (hs : ∑ i, p i = 1) (hx : x ≠ 0) :
    ∃ i j, p i * x * p j ≠ 0 := by
  by_contra! h
  apply hx
  calc
    x = (∑ i, p i) * x * (∑ j, p j) := by rw [hs,one_mul,mul_one]
    _ = 0 := by simp only [Finset.sum_mul,Finset.mul_sum,h,Finset.sum_const_zero]

theorem corner_isometry (ht : t ≠ 0)
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    {p q : H →L[ℂ] H}
    (hp : p ∈ stateCentralizer M ξ) (hq : q ∈ stateCentralizer M ξ)
    (hps : star p = p) (hqs : star q = q) (hpp : p*p = p)
    (hc : ∀ a ∈ stateCentralizer M ξ, ∃ b ∈ B, p*a*p = p*b)
    (hc' : ∀ a ∈ stateCentralizer M ξ, ∃ b ∈ B, q*a*q = q*b)
    (hx : stateEigen M ξ t x) (hn : x ≠ 0) (hr : x*p = x) (hl : q*x = x)
    (hb : x ∈ B.commutant) :
    ∃ v, stateEigen M ξ t v ∧ v ∈ B.commutant ∧ star v*v = p ∧ v*star v = q := by
  obtain ⟨ha,hb'⟩ := eigen_products M ξ ht hx
  obtain ⟨c,hc₁⟩ := corner_support _ B hf hp hps hc hn hr ha hb
  have hl' := congrArg star hl
  rw [star_mul,hqs] at hl'
  obtain ⟨d,hc₂⟩ := corner_support _ B hf hq hqs hc' (star_ne_zero.mpr hn) hl'
    (by rw [star_star]; exact hb') (B.commutant.toStarSubalgebra.star_mem' hb)
  rw [star_star] at hc₂
  obtain ⟨r,hr',hl''⟩ := normalize_corner hps hpp hn hr hl hc₁ hc₂
  refine ⟨(r:ℂ) • x,?_,B.commutant.toStarSubalgebra.smul_mem hb _,hr',hl''⟩
  simpa only [zero_smul,add_zero,Complex.coe_smul] using eigen_combination M ξ hx hx r 0

end
end Entropy
