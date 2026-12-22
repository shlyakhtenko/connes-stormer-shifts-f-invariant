import Entropy.Matrix.CornerIsometry

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

theorem commuting_corner {I : Type} [Fintype I]
    (ht : t ≠ 0)
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hz : stateEigen M ξ t x) (hn : x ≠ 0) (hb' : x ∈ B.commutant)
    (p : I → H →L[ℂ] H) (hs : ∑ i, p i = 1)
    (hp : ∀ i, p i ∈ stateCentralizer M ξ) (ha : ∀ i, star (p i) = p i)
    (hi : ∀ i, p i*p i = p i) (hd : ∀ i, p i ∈ B.commutant)
    (hc : ∀ i, ∀ a ∈ stateCentralizer M ξ, ∃ b ∈ B, p i*a*p i = p i*b) :
    ∃ i j v, stateEigen M ξ t v ∧ v ≠ 0 ∧ star v*v = p j ∧ v*star v = p i ∧
      vecForm ξ (p i) = (t:ℂ) * vecForm ξ (p j) ∧
      ∀ b ∈ B, v*(p j*b)*star v = p i*b := by
  obtain ⟨i,j,hij⟩ := compress_nonzero p hs hn
  have hr : p i*x*p j*p j = p i*x*p j := by rw [mul_assoc,hi]
  have hl : p i*(p i*x*p j) = p i*x*p j := by simp only [← mul_assoc,hi]
  obtain ⟨v,hv,hmv,h₁,h₂⟩ := corner_isometry M B ξ ht hf (hp j) (hp i)
    (ha j) (ha i) (hi j) (hc j) (hc i) (eigen_corner M ξ hz (hp i) (hp j)) hij hr hl
    (B.commutant.mul_mem (B.commutant.mul_mem (hd i) hb') (hd j))
  have he := hv.2 (star v) (M.toStarSubalgebra.star_mem' hv.1)
  rw [h₁,h₂] at he
  refine ⟨i,j,v,hv,?_,h₁,h₂,he,?_⟩
  · intro h
    rw [h,mul_zero] at h₁
    exact hij (by rw [← h₁,mul_zero])
  intro b hmem
  have hcomm := mem_commutant_iff.mp (B.commutant.toStarSubalgebra.star_mem' hmv) b hmem
  simp only [← h₁,mul_assoc]
  rw [hcomm]
  simp only [← mul_assoc,h₂,hi]

theorem mirror_corner [Nontrivial H] {I : Type} [Fintype I]
    (ht : t ≠ 0) (hsep : ∀ a ∈ M, a ξ = 0 → a = 0)
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hb : B ≤ stateCentralizer M ξ)
    (hx : stateEigen M ξ t x) (w : H) (hw : ⟪x ξ,w⟫_ℂ ≠ 0)
    (hm : ∀ u ∈ B, u ∈ unitary (H →L[ℂ] H) →
      ∃ b ∈ M.commutant, b ∈ unitary (H →L[ℂ] H) ∧ u ξ = b ξ ∧ u w = b w)
    (p : I → H →L[ℂ] H) (hs : ∑ i, p i = 1)
    (hp : ∀ i, p i ∈ stateCentralizer M ξ) (ha : ∀ i, star (p i) = p i)
    (hi : ∀ i, p i*p i = p i) (hd : ∀ i, p i ∈ B.commutant)
    (hc : ∀ i, ∀ a ∈ stateCentralizer M ξ, ∃ b ∈ B, p i*a*p i = p i*b) :
    ∃ i j v, stateEigen M ξ t v ∧ v ≠ 0 ∧ star v*v = p j ∧ v*star v = p i ∧
      vecForm ξ (p i) = (t:ℂ) * vecForm ξ (p j) ∧
      ∀ b ∈ B, v*(p j*b)*star v = p i*b := by
  obtain ⟨z,hz,hn,hb'⟩ := mirror_average M B ξ hsep hb hx w hw hm
  exact commuting_corner M B ξ ht hf hz hn hb' p hs hp ha hi hd hc

end
end Entropy
