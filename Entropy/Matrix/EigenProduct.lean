import Entropy.Matrix.FactorLift
import Entropy.Matrix.FactorCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

theorem eigen_multiply {s : ℝ} {y : H →L[ℂ] H}
    (hx : stateEigen M ξ t x) (hy : stateEigen M ξ s y) :
    stateEigen M ξ (t*s) (x*y) := by
  refine ⟨M.mul_mem hx.1 hy.1,fun z hz => ?_⟩
  rw [mul_assoc,hx.2 _ (M.mul_mem hy.1 hz),mul_assoc y,
    hy.2 _ (M.mul_mem hz hx.1),Complex.ofReal_mul,mul_assoc,← mul_assoc z,mul_assoc (t:ℂ)]

theorem eigen_cancel {s : ℝ} {y : H →L[ℂ] H} (ht : t ≠ 0)
    (hx : stateEigen M ξ t x) (hy : stateEigen M ξ (t*s) y) :
    stateEigen M ξ s (star x*y) := by
  have hm := M.toStarSubalgebra.star_mem' hx.1
  refine ⟨M.mul_mem hm hy.1,fun z hz => ?_⟩
  apply mul_left_cancel₀ (show (t:ℂ) ≠ 0 by exact_mod_cast ht)
  rw [mul_assoc (star x),← eigen_adjoint M ξ hx _ (M.mul_mem hy.1 hz),
    mul_assoc y,hy.2 _ (M.mul_mem hz hm),Complex.ofReal_mul,mul_assoc,mul_assoc z]

def eigenFrame (t : ℝ) :=
  ∃ (n : ℕ) (u : Fin n → H →L[ℂ] H),
    (∀ i, stateEigen M ξ t (u i)) ∧ ∑ i, u i*star (u i) = 1

theorem product_decomposition {s : ℝ} (ht : t ≠ 0) (hf : eigenFrame M ξ t)
    (hx : stateEigen M ξ (t*s) x) :
    ∃ (n : ℕ) (u v : Fin n → H →L[ℂ] H),
      (∀ i, stateEigen M ξ t (u i)) ∧ (∀ i, stateEigen M ξ s (v i)) ∧
      ∑ i, u i*v i = x := by
  obtain ⟨n,u,hu,he⟩ := hf
  refine ⟨n,u,fun i => star (u i)*x,hu,fun i => eigen_cancel M ξ ht (hu i) hx,?_⟩
  simp only [← mul_assoc,← Finset.sum_mul,he,one_mul]

theorem homogeneous_frame
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0)
    (ht : t ≠ 0) (hx : stateEigen M ξ t x) (hn : x ≠ 0)
    (hr : x*(star x*x) = x) : eigenFrame M ξ t := by
  have hne : x*star x ≠ 0 := by
    intro he
    rw [← mul_assoc,he,zero_mul] at hr
    exact hn hr.symm
  have htr (a) (ha : a ∈ stateCentralizer M ξ) :
      vecForm ξ (star a*a) = vecForm ξ (a*star a) := by
    obtain ⟨hm,hc⟩ := (stateCentralizer_iff M ξ a).mp ha
    exact (hc (star a) (M.toStarSubalgebra.star_mem' hm)).symm
  obtain ⟨n,a,ha⟩ := factor_cover _ ξ hf
    (fun a h => hsep a ((stateCentralizer_iff M ξ a).mp h).1) htr
    (eigen_products M ξ ht hx).2 hne (by rw [star_mul,star_star])
    (by rw [← mul_assoc,mul_assoc x (star x) x,hr])
  refine ⟨n,fun i => (a i).val*x,fun i => ?_,?_⟩
  · simpa only [mul_one] using eigen_corner M ξ hx (a i).property (stateCentralizer M ξ).one_mem
  · simpa only [star_mul,mul_assoc] using ha

end
end Entropy
