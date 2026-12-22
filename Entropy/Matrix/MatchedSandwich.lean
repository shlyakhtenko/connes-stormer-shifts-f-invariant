import Entropy.Matrix.InverseSandwich
import Entropy.Matrix.MatchedCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)

theorem matched_sandwich (ht : t ≠ 0) (h : matchedCorner M ξ N η θ t) :
    ∃ (v : H →L[ℂ] H) (w : K →L[ℂ] K),
      stateEigen M ξ t v ∧ v ≠ 0 ∧ stateEigen N η t w ∧ w ≠ 0 ∧
      v*(star v*v) = v ∧ w*(star w*w) = w ∧
      carriesSandwich _ _ θ v w ∧ carriesSandwich _ _ θ (star v) (star w) := by
  obtain ⟨p,q,v,w,hv,hn,h₁,h₂,hw,hn',h₃,h₄,hp,_,he⟩ := h
  have hp' : (θ p).val*(θ p).val = (θ p).val := by
    have h : θ p * θ p = θ p := by rw [← map_mul,hp]
    exact congrArg Subtype.val h
  have hvr := initial_support (congrArg Subtype.val hp) h₁
  have hwr := initial_support hp' h₃
  have hvl := congrArg star hvr
  have hwl := congrArg star hwr
  rw [star_mul,← h₁,star_mul,star_star,h₁] at hvl
  rw [star_mul,← h₃,star_mul,star_star,h₃] at hwl
  have hvv : v*(star v*v) = v := by rw [h₁,hvr]
  have hww : w*(star w*w) = w := by rw [h₃,hwr]
  have hf : carriesSandwich _ _ θ v w := by
    rintro _ _ ⟨a,rfl,rfl⟩
    obtain ⟨b,hb,hb'⟩ := he (p*a*p) (by simp only [← mul_assoc,hp]; rw [mul_assoc _ p p,hp])
    rw [map_mul,map_mul] at hb'
    change v*(p.val*a.val*p.val)*star v = b.val at hb
    change w*((θ p).val*(θ a).val*(θ p).val)*star w = (θ b).val at hb'
    rw [← mul_assoc,← mul_assoc,hvr,mul_assoc _ p.val,hvl] at hb
    rw [← mul_assoc,← mul_assoc,hwr,mul_assoc _ (θ p).val,hwl] at hb'
    exact ⟨b,hb,hb'⟩
  refine ⟨v,w,hv,hn,hw,hn',hvv,hww,hf,inverse_sandwich _ _ θ hvv hww
    ⟨p,h₁,h₃⟩ ⟨q,h₂,h₄⟩ hf ?_⟩
  intro a ha
  have hav := eigen_corner M ξ hv ha (stateCentralizer M ξ).one_mem
  rw [mul_one] at hav
  rw [mul_assoc]
  exact (eigen_cross M ξ ht hv hav).1

end
end Entropy
