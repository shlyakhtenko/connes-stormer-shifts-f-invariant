import Entropy.Matrix.ArakiValue

namespace Entropy
open Matrix VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1300000
attribute [local instance] vpGroup vpSpace
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] [Nonempty I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)
  (v : H) (hv : ‖v‖ = 1) (h : A ≤ N.commutant)

/-- Conditional entropy defined by the spectral logarithm for the product of the marginals. -/
def HasConditionalValue (A N : VonNeumannAlgebra H) (c : ℝ) : Prop :=
  ∃ z : Matrix I I ℂ, productForm f v z 1 = 1 ∧
    (∀ x ∈ A, ∀ y ∈ N, productForm f v z (x*y) = vecForm v x * vecForm v y) ∧
    HasArakiValue (A ⊔ N) v (productPositive f v (A ⊔ N) z)
      (vonEntropy (vectorDensity f v hv) - c)

include hf h hv in
theorem araki_conditional_iff (c : ℝ) :
    HasConditionalValue f v hv A N c ↔ c = traceConditional f v A N := by
  constructor
  · rintro ⟨z,_,hz,hd⟩
    obtain ⟨hi,he⟩ := modular_marginal_value f hf v hv h z hz
    rw [araki_value_iff _ _ _ hv hi] at hd
    linarith
  intro hc
  obtain ⟨z,hu,hz⟩ := marginal_product f hf h v hv
  obtain ⟨hi,he⟩ := modular_marginal_value f hf v hv h z hz
  refine ⟨z,hu,hz,(araki_value_iff _ _ _ hv hi _).mpr ?_⟩
  linarith

include hf h hv in
theorem araki_trace_iff (c : ℝ) (z : Matrix I I ℂ)
    (hz : ∀ X, ∀ y ∈ N, productForm f v z (f X*y) = siteTrace I X * vecForm v y) :
    HasConditionalValue f v hv A N c ↔
      HasArakiValue (A ⊔ N) v (productPositive f v (A ⊔ N) z) (Real.log (Fintype.card I) - c) := by
  obtain ⟨hi,he⟩ := modular_trace_value f hf v hv h z hz
  rw [araki_conditional_iff f hf v hv h,araki_value_iff _ _ _ hv hi]
  constructor <;> intro <;> linarith

variable [Nontrivial H]

include hf hv h in
theorem araki_factor_entropy (c : ℝ) :
    HasConditionalValue f v hv A N c ↔ c = factorEntropy v A N := by
  rw [araki_conditional_iff f hf v hv h,factor_entropy_eq f hf v hv h]

include hf hv h in
theorem araki_duality :
    let c := factorEntropy v A N
    let d := vonEntropy (vectorDensity f v hv)
    HasConditionalValue f v hv A N c ∧
    HasConditionalValue f v hv A (A ⊔ N).commutant (-c) ∧
    -d ≤ c ∧ c ≤ d ∧
    (c = -d ↔ independentSites v A (A ⊔ N).commutant) ∧
    (c = d ↔ independentSites v A N) := by
  have he : A ≤ (A ⊔ N).commutant.commutant := by rw [commutant_commutant]; exact le_sup_left
  dsimp only
  rw [araki_conditional_iff f hf v hv h,araki_conditional_iff f hf v hv he,
    factor_entropy_eq f hf v hv h]
  obtain ⟨hl,hle⟩ := conditional_lower_iff f hf v hv h
  obtain ⟨hu,hue⟩ := conditional_upper_iff f hf v hv h
  exact ⟨rfl,by linarith [trace_duality f hf v hv h],hl,hu,hle,hue⟩

end
end Entropy
