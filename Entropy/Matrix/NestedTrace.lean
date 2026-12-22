import Entropy.Matrix.FiniteChainBound

namespace Entropy
open Matrix VonNeumannAlgebra MeasureTheory
open scoped Kronecker InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1300000
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
  {A N C : VonNeumannAlgebra H}
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hf : representsFactor A f)
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hg : representsFactor N g)
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hj : representsFactor (A ⊔ N) j) (ht : ∀ X Y, j (X ⊗ₖ Y) = f X * g Y)
  (v : H) (hv : ‖v‖ = 1) (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant)

omit [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J] in
theorem site_trace_tensor (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    siteTrace (I × J) (X ⊗ₖ Y) = siteTrace I X * siteTrace J Y := by
  simp only [siteTrace,LinearMap.coe_mk,AddHom.coe_mk,trace_kronecker,
    Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev]
  ring

include hg ht hc in
omit [Nonempty I] [Nonempty J] in
theorem nested_trace_product (τ σ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
    (htau : ∀ X, ∀ y ∈ C, τ (j X*y) = siteTrace (I × J) X * vecForm v y)
    (hsig : ∀ Y, ∀ y ∈ C, σ (g Y*y) = siteTrace J Y * vecForm v y)
    (X : Matrix I I ℂ) (y : H →L[ℂ] H) (hy : y ∈ N ⊔ C) :
    τ (f X*y) = siteTrace I X * σ y := by
  let p := τ.comp (LinearMap.mul ℂ _ (f X))
  let q := siteTrace I X • σ
  have hn : N ≤ C.commutant := le_sup_right.trans hc
  refine product_unique g hg hn p q ?_ y hy
  intro a b z hz
  change τ (f X * (g (single a b 1) * z)) = siteTrace I X * σ (g (single a b 1) * z)
  rw [← mul_assoc,← ht,htau _ _ hz,hsig _ _ hz,site_trace_tensor,mul_assoc]

variable [Nontrivial H]
include hf hg hj hv h hc in
theorem chain_upper_divergence_iff :
    ChainUpper v A N C ↔
      siteDivergence f v (A ⊔ (N ⊔ C)) + siteDivergence g v (N ⊔ C) ≤
        siteDivergence j v (A ⊔ N ⊔ C) := by
  have ha : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  rw [ChainUpper,factor_entropy_eq j hj v hv hc,
    factor_entropy_eq g hg v hv (le_sup_right.trans hc),factor_entropy_eq f hf v hv ha]
  unfold traceConditional
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  constructor <;> intro <;> linarith

end
end Entropy
