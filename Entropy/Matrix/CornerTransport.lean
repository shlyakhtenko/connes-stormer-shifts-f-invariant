import Entropy.Matrix.MatchedUnit

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem corner_transport
    (N : VonNeumannAlgebra K)
    (θ : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (p q : M.toStarSubalgebra) (v : H →L[ℂ] H) (w : K →L[ℂ] K)
    (hb : B ≤ M)
    (hc : ∀ a ∈ M, ∃ b ∈ B, p.val*a*p.val = p.val*b)
    (hv : ∀ b ∈ B, v*(p.val*b)*star v = q.val*b)
    (hw : ∀ b : M.toStarSubalgebra, b.val ∈ B →
      w*((θ p).val*(θ b).val)*star w = (θ q).val*(θ b).val) :
    ∀ a : M.toStarSubalgebra, p*a*p = a →
      ∃ y : M.toStarSubalgebra, v*a.val*star v = y.val ∧
        w*(θ a).val*star w = (θ y).val := by
  intro a ha
  obtain ⟨b,hb',he⟩ := hc a.val a.property
  let d : M.toStarSubalgebra := ⟨b,hb hb'⟩
  have h : a = p*d := ha.symm.trans (Subtype.ext he)
  refine ⟨q*d,?_,?_⟩
  · rw [h]
    exact hv b hb'
  rw [h,map_mul,map_mul]
  exact hw d hb'

end
end Entropy
