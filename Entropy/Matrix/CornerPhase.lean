import Entropy.Matrix.EigenCross
import Entropy.Matrix.FactorCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

theorem corner_phase (ht : t ≠ 0) (hx : stateEigen M ξ t x)
    {y p : H →L[ℂ] H} (hy : stateEigen M ξ t y)
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : p*p = p) (hn : p ≠ 0) (hx' : star x*x = p) (hy' : star y*y = p)
    (hq : x*star x = y*star y)
    (he : ∀ a ∈ stateCentralizer M ξ, x*(p*a*p)*star x = y*(p*a*p)*star y) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ y = c • x := by
  have h₁ := initial_support hp hx'
  have h₂ := initial_support hp hy'
  have hs : star p = p := by rw [← hx',star_mul,star_star]
  have h₃ := congrArg star h₁
  rw [star_mul,hs] at h₃
  have h₄ : x*(star x*y) = y := by rw [← mul_assoc,hq,mul_assoc,hy',h₂]
  have hm := (eigen_cross M ξ ht hx hy).1
  have hpm : p ∈ stateCentralizer M ξ := hx' ▸ (eigen_products M ξ ht hx).1
  obtain ⟨c,hc⟩ := factor_corner _ hf hpm hn hm (by
    intro a ha
    calc
      star x*y*a*p = star x*(y*(p*a*p)*star y)*y := by
        simp only [mul_assoc,hy',hp]
        rw [← mul_assoc y p,h₂]
      _ = star x*(x*(p*a*p)*star x)*y := by rw [he a ha]
      _ = p*a*(star x*y) := by simp only [← mul_assoc,hx',hp]; rw [mul_assoc (p*a) p (star x),h₃])
  have hyc : y = c • x := by rw [← h₄,hc,mul_smul_comm,h₁]
  refine ⟨c,?_,hyc⟩
  rw [hyc,star_smul,smul_mul_assoc,mul_smul_comm,hx',smul_smul] at hy'
  have h : star c*c = 1 := smul_left_injective ℂ hn (hy'.trans (one_smul ℂ p).symm)
  have hh := congrArg norm h
  rw [norm_mul,norm_star,norm_one] at hh
  nlinarith [norm_nonneg c]

end
end Entropy
