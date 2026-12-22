import Entropy.Matrix.JointError

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


variable [Nonempty I] (v : H) (hv : ‖v‖ = 1)
include hf hv in
theorem complementary_inf_eq (h : A ≤ N.commutant) {a : ℝ} (ha : 0 < a) :
    siteInf f v (A ⊔ N) (a * Fintype.card I) +
      siteInf f v (A ⊔ (A ⊔ N).commutant) (a⁻¹ * Fintype.card I) = 1 := by
  refine le_antisymm ?_ (complementary_inf f hf v hv ha N)
  let c := siteInf f v (A ⊔ N) (a * Fintype.card I) +
    siteInf f v (A ⊔ (A ⊔ N).commutant) (a⁻¹ * Fintype.card I)
  have he : ∀ z ∈ (jointSpace f v a A N).topologicalClosure, c ≤ 1 + jointError v a z := by
    intro z hz
    change z ∈ closure (jointSpace f v a A N : Set _) at hz
    refine closure_minimal (s := (jointSpace f v a A N : Set _))
      (t := {p | c ≤ 1 + jointError (I := I) v a p}) ?_ ?_ hz
    · rintro _ ⟨x,hx,y,hy,rfl⟩
      rw [relative_commutant_join f hf h] at hy
      have hc : ∀ i k, Commute (siteEntry f i k y) (star x) := by
        intro i k
        have hm : A ≤ (A ⊔ N).commutant.commutant := by
          rw [commutant_commutant]
          exact le_sup_left
        have hs := entry_mem_conditioning f hf hm i k y hy
        exact (mem_commutant_iff.mp hs _ ((A ⊔ N).toStarSubalgebra.star_mem' hx)).symm
      change c ≤ 1 + jointError v a (jointTrial f v a x y)
      rw [← joint_error_eq f v a hv ha x y hc]
      exact add_le_add (site_inf_le f v _ (by positivity) x hx)
        (site_inf_le f v _ (by positivity) y hy)
    · apply isClosed_le continuous_const
      unfold jointError
      fun_prop
  simpa only [joint_error_zero,add_zero] using he _ (joint_density f hf v a h ha)

end
end Entropy
