import Entropy.Matrix.WordPair
import Entropy.Matrix.MatchedSandwich

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (N : VonNeumannAlgebra K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)


variable {M N θ} {v : H →L[ℂ] H} {w : K →L[ℂ] K}
    {a c : H →L[ℂ] H} {b d : K →L[ℂ] K}

theorem wordPair.unique (h : carriesSandwich M N θ (star v) (star w))
    (ha : wordPair M N θ v w a b) (hc : wordPair M N θ v w a d) : b = d := by
  have h₁ := graph_unique _ _ θ (wordPair.left_inner h ha ha) (wordPair.left_inner h ha hc)
  have h₂ := graph_unique _ _ θ (wordPair.left_inner h hc ha) (wordPair.left_inner h hc hc)
  apply sub_eq_zero.mp
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  rw [star_sub,sub_mul,mul_sub,mul_sub,h₁,h₂,sub_self,sub_self,sub_self]

theorem wordPair.reverse (ha : wordPair M N θ v w a b) :
    wordPair N M θ.symm w v b a := by
  induction ha with
  | term x y =>
    have h := wordPair.term (θ := θ.symm) (v := w) (w := v) (θ x) (θ y)
    rw [θ.symm_apply_apply,θ.symm_apply_apply] at h
    exact h
  | add _ _ hx hy => exact hx.add hy

theorem wordPair.left (ha : wordPair M N θ v w a b) (e : M.toStarSubalgebra) :
    wordPair M N θ v w (e.val*a) ((θ e).val*b) := by
  induction ha with
  | term x y =>
    have h := wordPair.term (θ := θ) (v := v) (w := w) (e*x) y
    rw [map_mul] at h
    simp only [← mul_assoc]
    exact h
  | add _ _ hx hy => rw [mul_add,mul_add]; exact hx.add hy

theorem wordPair.smul (ha : wordPair M N θ v w a b) (r : ℂ) :
    wordPair M N θ v w (r • a) (r • b) := by
  have h := ha.left (r • 1)
  rw [map_smul,map_one] at h
  change wordPair M N θ v w ((r • (1 : H →L[ℂ] H))*a) ((r • (1 : K →L[ℂ] K))*b) at h
  rwa [smul_mul_assoc,smul_mul_assoc,one_mul,one_mul] at h

theorem wordPair.zero (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (v : H →L[ℂ] H) (w : K →L[ℂ] K) : wordPair M N θ v w 0 0 := by
  have h := wordPair.term (θ := θ) (v := v) (w := w) 0 0
  simpa using h

end
end Entropy
