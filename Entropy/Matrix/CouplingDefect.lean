import Entropy.Matrix.FiniteConditioning
import Entropy.Matrix.CyclicSupport
import Entropy.Matrix.CouplingLimits
import Entropy.Matrix.ProductEigenvalues

namespace Entropy
open Matrix VonNeumannAlgebra
noncomputable section
variable {H G I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  {A N L : VonNeumannAlgebra H} (v : H) (hv : ‖v‖ = 1)
  (f : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hf : representsFactor A f)

include hv hf in
theorem coupling_defect (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (U : Finset G) (h : A ≤ L.commutant) (hl : N ≤ L)
    (hm : vonEntropy (vectorDensity f v hv) = size U * spectralSum w)
    (he : size U * spectralSum w + factorEntropy v A N = eigenEntropy w U) :
    let d := size U * spectralSum w + factorEntropy v A L
    0 ≤ d ∧ d ≤ eigenEntropy w U ∧ d ≤ Fintype.card I * Real.log (U.card + 1) ∧
      (d = 0 ↔ independentSites v A (A ⊔ L).commutant) := by
  rw [factor_entropy_eq f hf v hv (h.trans (vn_commute_mono hl))] at he
  rw [factor_entropy_eq f hf v hv h, ← hm, ← (conditional_lower_iff f hf v hv h).2]
  have hu : vonEntropy (vectorDensity f v hv) + traceConditional f v A L ≤ eigenEntropy w U :=
    (add_le_add hm.le (trace_conditional_anti f v hv A hl)).trans he.le
  exact ⟨by linarith [(conditional_lower_iff f hf v hv h).1], hu,
    hu.trans (eigen_entropy_bound w U hw ht).2, by constructor <;> intro heq <;> linarith⟩

open scoped InnerProductSpace

/- Vanishing for one block places every translate of the coupling vector
by that block in the closed orbit of the conditioning algebra. -/
include hv hf in
theorem defect_orbit (h : A ≤ L.commutant)
    (hd : ∀ i j, i ≠ j → ⟪v,siteUnit f i j v⟫_ℂ = 0)
    (hp : ∀ i, ⟪v,siteUnit f i i v⟫_ℂ ≠ 0)
    (hz : factorEntropy v A L + vonEntropy (vectorDensity f v hv) = 0)
    (x : H →L[ℂ] H) (hx : x ∈ A) : x v ∈ vectorOrbit L v :=
  have hi := (conditional_lower_iff f hf v hv h).2.mp
    ((factor_entropy_eq f hf v hv h).symm.trans (eq_neg_of_add_eq_zero_left hz))
  have hs : A.commutant ⊓ L.commutant ≤ (A ⊔ L).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip inf_le_left) (vn_commute_flip inf_le_right))
  product_cyclic_vectors f hf v h hd hp
    (fun a ha y hy hy' => hi a ha y (hs (vn_inf_mem hy hy'))) x hx

end
end Entropy
