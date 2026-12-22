import Entropy.Matrix.CentralEigen
import Entropy.Matrix.FactorCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

theorem eigen_cross (ht : t ≠ 0) (hx : stateEigen M ξ t x)
    {y : H →L[ℂ] H} (hy : stateEigen M ξ t y) :
    star x*y ∈ stateCentralizer M ξ ∧ x*star y ∈ stateCentralizer M ξ := by
  have ha := M.toStarSubalgebra.star_mem' hx.1
  have hb := M.toStarSubalgebra.star_mem' hy.1
  constructor
  · apply (stateCentralizer_iff M ξ _).mpr
    refine ⟨M.mul_mem ha hy.1,fun z hz => ?_⟩
    change vecForm ξ (star x*y*z) = vecForm ξ (z*(star x*y))
    apply mul_left_cancel₀ (show (t:ℂ) ≠ 0 by exact_mod_cast ht)
    rw [mul_assoc,← mul_assoc z,← eigen_adjoint M ξ hx _ (M.mul_mem hy.1 hz),
      ← hy.2 _ (M.mul_mem hz ha),mul_assoc]
  · apply (stateCentralizer_iff M ξ _).mpr
    refine ⟨M.mul_mem hx.1 hb,fun z hz => ?_⟩
    change vecForm ξ (x*star y*z) = vecForm ξ (z*(x*star y))
    rw [mul_assoc,← mul_assoc z,hx.2 _ (M.mul_mem hb hz),
      eigen_adjoint M ξ hy _ (M.mul_mem hz hx.1),mul_assoc]

theorem initial_support {p : H →L[ℂ] H} (hp : p*p = p) (hx : star x*x = p) :
    x*p = x := by
  have hs : star p = p := by rw [← hx,star_mul,star_star]
  apply sub_eq_zero.mp
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  simp only [star_sub,star_mul,hs,sub_mul,mul_sub,mul_assoc]
  rw [← mul_assoc (star x) x,hx,hp]
  simp [hp]

end
end Entropy
