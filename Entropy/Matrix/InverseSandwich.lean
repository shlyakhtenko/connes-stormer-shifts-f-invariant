import Entropy.Matrix.CentralGraph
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


def carriesSandwich (v : H →L[ℂ] H) (w : K →L[ℂ] K) : Prop :=
  ∀ a b, centralGraph M N θ a b → centralGraph M N θ (v*a*star v) (w*b*star w)

theorem graph_unique {a : H →L[ℂ] H} {b c : K →L[ℂ] K}
    (hb : centralGraph M N θ a b) (hc : centralGraph M N θ a c) : b = c := by
  obtain ⟨u,rfl,rfl⟩ := hb
  obtain ⟨v,hv,rfl⟩ := hc
  rw [show u = v from Subtype.ext hv]

theorem inverse_sandwich {v : H →L[ℂ] H} {w : K →L[ℂ] K}
    (hp : v*(star v*v) = v) (hw : w*(star w*w) = w)
    (hi : centralGraph M N θ (star v*v) (star w*w))
    (hq : centralGraph M N θ (v*star v) (w*star w))
    (h : carriesSandwich M N θ v w)
    (hm : ∀ a ∈ M, star v*a*v ∈ M) :
    carriesSandwich M N θ (star v) (star w) := by
  intro a b ha
  rw [star_star,star_star]
  have ha' : a ∈ M := by obtain ⟨u,rfl,_⟩ := ha; exact u.property
  let z : M.toStarSubalgebra := ⟨_,hm a ha'⟩
  have hz : centralGraph M N θ (star v*a*v) (θ z).val := ⟨z,rfl,rfl⟩
  have he := h _ _ hz
  have hq' := (hq.mul ha).mul hq
  simp only [mul_assoc] at he hq'
  have h₁ := graph_unique M N θ he hq'
  have hi' := (hi.mul hz).mul hi
  have h₂ := congrArg star hp
  simp only [star_mul,star_star] at h₂
  have he' : star v*v*(star v*a*v)*(star v*v) = star v*a*v := by
    rw [← mul_assoc (star v*v) _ v,← mul_assoc (star v*v) (star v) a,h₂,mul_assoc,hp]
  rw [he'] at hi'
  have h₃ := congrArg star hw
  simp only [star_mul,star_star] at h₃
  have he'' : star w*w*(θ z).val*(star w*w) = star w*b*w := by
    calc
      _ = star w * (w * ((θ z).val * star w)) * w := by simp only [mul_assoc]
      _ = star w * ((w*star w)*b*(w*star w)) * w := by rw [h₁]; simp only [mul_assoc]
      _ = _ := by
        rw [← mul_assoc (star w) _ (w*star w),← mul_assoc (star w) (w*star w) b,
          ← mul_assoc (star w) w,h₃,mul_assoc,mul_assoc w,hw]
  rwa [he''] at hi'

end
end Entropy
