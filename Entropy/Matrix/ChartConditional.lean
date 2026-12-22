import Entropy.Matrix.VectorDensity
import Entropy.Matrix.ConditionalMass

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open Unitary
variable (v : H) (h : A ≤ N.commutant)
  (e : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix I I ℂ) (he : ∀ X, siteTrace I (e X) = siteTrace I X)

theorem site_trace_rotate (u : unitary (Matrix I I ℂ)) (X : Matrix I I ℂ) :
    siteTrace I ((conjStarAlgAut ℂ _ u).symm X) = siteTrace I X := by
  suffices hh : ∀ Y, siteTrace I (conjStarAlgAut ℂ _ u Y) = siteTrace I Y by
    simpa only [StarAlgEquiv.apply_symm_apply] using (hh ((conjStarAlgAut ℂ _ u).symm X)).symm
  intro Y
  change (Fintype.card I : ℂ)⁻¹ * (conjStarAlgAut ℂ _ u Y).trace = _
  rw [conjStarAlgAut_apply,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    Unitary.coe_star_mul_self,one_mul]
  rfl

include hf h he in
theorem rechart_energy (x : H →L[ℂ] H) (hx : x ∈ A ⊔ N) :
    traceEnergy (rechart f e) v x = traceEnergy f v x := by
  obtain ⟨z,hz⟩ := trace_root I
  apply Complex.ofReal_injective
  rw [← trace_energy_form _ _ z hz,← trace_energy_form _ _ z hz]
  apply product_unique (rechart f e) (rechart_factor f hf e) h _ _ _
    _ ((A ⊔ N).mul_mem ((A ⊔ N).toStarSubalgebra.star_mem' hx) hx)
  intro i j y hy
  have hh := product_factorizes (rechart f e) (rechart_factor f hf e) h v z
    (siteTrace I) hz (single i j 1) y hy
  exact hh.trans (by rw [← he (single i j 1)]
                     exact (product_factorizes f hf h v z (siteTrace I) hz _ y hy).symm)

include hf h he in
theorem rechart_conditional : traceConditional (rechart f e) v A N = traceConditional f v A N := by
  have hs (t : ℝ) : siteInf (rechart f e) v (A ⊔ N) t = siteInf f v (A ⊔ N) t := by
    unfold siteInf
    congr 1
    apply Set.image_congr
    intro x hx
    rw [siteCost,siteCost,rechart_energy f hf v h e he _
      ((A ⊔ N).toStarSubalgebra.star_mem' hx)]
  simp only [traceConditional,siteDivergence,siteKernel,hs]

end
end Entropy
