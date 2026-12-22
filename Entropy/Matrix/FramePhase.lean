import Entropy.Matrix.EigenCross
import Entropy.Matrix.FactorCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}


theorem frame_phase [Nontrivial H] {I J : Type} [Fintype J]
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (ht : t ≠ 0) (f g : I → H →L[ℂ] H) (k : J → I)
    (hu : ∀ i, stateEigen M ξ t (f i)) (hv : ∀ i, stateEigen M ξ t (g i))
    (h₁ : ∑ i, f (k i)*star (f (k i)) = 1)
    (h₂ : ∑ i, g (k i)*star (g (k i)) = 1)
    (he : ∀ i j a, a ∈ stateCentralizer M ξ →
      star (f i)*a*f j = star (g i)*a*g j) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, f i = c • g i := by
  let z := ∑ i, f (k i)*star (g (k i))
  have hz : z ∈ stateCentralizer M ξ :=
    (stateCentralizer M ξ).toStarSubalgebra.sum_mem
      fun i _ => (eigen_cross M ξ ht (hu (k i)) (hv (k i))).2
  have h (a) (ha : a ∈ stateCentralizer M ξ) (j) : z*(a*g j) = a*f j := by
    calc
      _ = ∑ i, f (k i)*star (f (k i))*(a*f j) := by
        unfold z
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc,mul_assoc (f (k i)) (star (f (k i))),← mul_assoc (star (g (k i))),
          ← he _ _ _ ha,mul_assoc (star (f (k i)))]
      _ = _ := by rw [← Finset.sum_mul,h₁,one_mul]
  have hj (j) : z*g j = f j := by simpa using h 1 (stateCentralizer M ξ).one_mem j
  obtain ⟨c,hc⟩ := hf z hz (by
    apply mem_commutant_iff.mpr
    intro a ha
    have e (i) : a*z*g (k i) = z*a*g (k i) := by rw [mul_assoc,hj,mul_assoc z,h a ha]
    have d := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => congrArg (fun b => b*star (g (k i))) (e i))
    simp only [mul_assoc,← Finset.mul_sum,h₂,mul_one] at d
    exact d)
  have eq (j) : f j = c • g j := by rw [← hj,hc,smul_mul_assoc,one_mul]
  refine ⟨c,?_,eq⟩
  simp only [eq,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,← Finset.smul_sum,h₂] at h₁
  have hn : star c*c = 1 := smul_left_injective ℂ (one_ne_zero : (1 : H →L[ℂ] H) ≠ 0)
    (h₁.trans (one_smul ℂ _).symm)
  have hh := congrArg norm hn
  rw [norm_mul,norm_star,norm_one] at hh
  nlinarith [norm_nonneg c]

end
end Entropy
