import Entropy.Matrix.InverseSandwich
import Entropy.Matrix.EigenCross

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


/-- Finite sums of terms avb paired with their proposed images. -/
inductive wordPair (v : H →L[ℂ] H) (w : K →L[ℂ] K) :
    (H →L[ℂ] H) → (K →L[ℂ] K) → Prop where
  | term (a b : M.toStarSubalgebra) :
      wordPair v w (a.val*v*b.val) ((θ a).val*w*(θ b).val)
  | add {a b c d} : wordPair v w a b → wordPair v w c d → wordPair v w (a+c) (b+d)

variable {M N θ} {v : H →L[ℂ] H} {w : K →L[ℂ] K}
    {a c : H →L[ℂ] H} {b d : K →L[ℂ] K}

theorem wordPair.adjoint (h : wordPair M N θ v w a b) :
    wordPair M N θ (star v) (star w) (star a) (star b) := by
  induction h with
  | term x y =>
    have he := wordPair.term (θ := θ) (v := star v) (w := star w) (star y) (star x)
    rw [map_star,map_star] at he
    simp only [star_mul,mul_assoc]
    exact he
  | add _ _ h₁ h₂ => rw [star_add,star_add]; exact h₁.add h₂

theorem wordPair.right_inner (h : carriesSandwich M N θ v w)
    (ha : wordPair M N θ v w a b) (hc : wordPair M N θ v w c d) :
    centralGraph M N θ (a*star c) (b*star d) := by
  induction ha with
  | add _ _ h₁ h₂ => rw [add_mul,add_mul]; exact h₁.add h₂
  | term x y =>
    induction hc with
    | add _ _ h₁ h₂ => rw [star_add,star_add,mul_add,mul_add]; exact h₁.add h₂
    | term u z =>
      have hg (e : M.toStarSubalgebra) : centralGraph M N θ e.val (θ e).val := ⟨e,rfl,rfl⟩
      have he := ((hg x).mul (h _ _ ((hg y).mul (hg z).adjoint))).mul (hg u).adjoint
      simp only [star_mul,mul_assoc] at he ⊢
      exact he

theorem wordPair.left_inner (h : carriesSandwich M N θ (star v) (star w))
    (ha : wordPair M N θ v w a b) (hc : wordPair M N θ v w c d) :
    centralGraph M N θ (star a*c) (star b*d) := by
  simpa only [star_star] using wordPair.right_inner h ha.adjoint hc.adjoint

end
end Entropy
