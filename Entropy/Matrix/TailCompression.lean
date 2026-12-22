import Entropy.Matrix.MatchedUnit
import Entropy.Matrix.RelativeJoin

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

theorem homogeneous_conjugation (hx : stateEigen M ξ t x)
    {a : H →L[ℂ] H} (ha : a ∈ stateCentralizer M ξ) :
    x*a*star x ∈ stateCentralizer M ξ := by
  obtain ⟨hm,hc⟩ := (stateCentralizer_iff M ξ a).mp ha
  have hs := M.toStarSubalgebra.star_mem' hx.1
  apply (stateCentralizer_iff M ξ _).mpr
  refine ⟨M.mul_mem (M.mul_mem hx.1 hm) hs,fun y hy => ?_⟩
  change vecForm ξ (x*a*star x*y) = vecForm ξ (y*(x*a*star x))
  have h : vecForm ξ (a*(star x*y*x)) = vecForm ξ (star x*y*x*a) :=
    hc _ (M.mul_mem (M.mul_mem hs hy) hx.1)
  rw [mul_assoc (x*a),mul_assoc x,hx.2 _ (M.mul_mem hm (M.mul_mem hs hy)),
    mul_assoc a,h,← mul_assoc y,eigen_adjoint M ξ hx _ (M.mul_mem hy (M.mul_mem hx.1 hm))]
  simp only [mul_assoc]

theorem tail_compression {I : Type} [Fintype I] [DecidableEq I]
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) {A N : VonNeumannAlgebra H}
    (hf : representsFactor A f) (hc : A ≤ N.commutant)
    (he : ∀ i j, ∃ s, stateEigen (A ⊔ N) ξ s (siteUnit f i j))
    (i : I) (a : H →L[ℂ] H) (ha : a ∈ stateCentralizer (A ⊔ N) ξ) :
    ∃ b ∈ stateCentralizer N ξ, siteUnit f i i*a*siteUnit f i i = siteUnit f i i*b := by
  have hm := ((stateCentralizer_iff _ _ _).mp ha).1
  have hz : siteEntry f i i a ∈ stateCentralizer (A ⊔ N) ξ := by
    apply (stateCentralizer (A ⊔ N) ξ).toStarSubalgebra.sum_mem
    intro k _
    obtain ⟨s,hs⟩ := he k i
    rw [← site_unit_star f k i]
    exact homogeneous_conjugation _ ξ hs ha
  refine ⟨_,(stateCentralizer_iff N ξ _).mpr ⟨entry_mem_conditioning f hf hc i i a hm,?_⟩,
    (site_entry_left f i i i i a).symm⟩
  intro y hy
  exact ((stateCentralizer_iff _ _ _).mp hz).2 y ((show N ≤ A ⊔ N from le_sup_right) hy)

end
end Entropy
