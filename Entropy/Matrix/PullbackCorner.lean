import Entropy.Matrix.MatchedUnit

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem pullback_corner
    (N C : VonNeumannAlgebra K)
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (hb : ∀ b : M.toStarSubalgebra, b.val ∈ B ↔ (θ b).val ∈ C)
    (hle : C ≤ N) (p : M.toStarSubalgebra)
    (hc : ∀ a ∈ N, ∃ b ∈ C, (θ p).val*a*(θ p).val = (θ p).val*b) :
    ∀ a ∈ M, ∃ b ∈ B, p.val*a*p.val = p.val*b := by
  intro a ha
  let d : M.toStarSubalgebra := ⟨a,ha⟩
  obtain ⟨b,hb',he⟩ := hc (θ d).val (θ d).property
  let e : N.toStarSubalgebra := ⟨b,hle hb'⟩
  refine ⟨(θ.symm e).val,(hb _).mpr ?_,?_⟩
  · rw [θ.apply_symm_apply]
    exact hb'
  have h : p*d*p = p*θ.symm e := by
    apply θ.injective
    rw [map_mul,map_mul,map_mul]
    change θ p * θ d * θ p = θ p * θ (θ.symm e)
    rw [θ.apply_symm_apply]
    exact Subtype.ext he
  exact congrArg Subtype.val h

end
end Entropy
