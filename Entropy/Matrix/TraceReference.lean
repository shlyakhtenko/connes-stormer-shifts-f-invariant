import Entropy.Matrix.ReferenceQuotient
import Entropy.Matrix.PhaseQuotient

namespace Entropy
open WithLp ClosedSubmodule Matrix Filter VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder Topology Kronecker
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance] vpGroup vpSpace
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [Fintype I] [DecidableEq I] [Nonempty I]
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (B : VonNeumannAlgebra H)
  (z : Matrix I I ℂ) (hz : ∀ i j, (star z * z) i j = siteTrace I (single i j 1))
  (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
  (hs : ∀ a ∈ B, a v = 0 → a = 0)


include hz hc hs in
theorem trace_reference_mem (t : ℝ) :
    tracePhase f v B z hz hc hs t * star (modularPhase (orbitStandard B v hc hs) t) ∈ B := by
  rw [modularPhase_star]
  refine reference_quotient_mem B (productPositive f v B z) v
    (fun p : I × I => productVector f v z p.1 p.2) ?_ hc hs ((Fintype.card I : ℝ)^2)
    ?_ (traceStandard f v B z hz hc hs) rfl t
  · intro a
    change productForm f v z a.val = _
    simp only [productForm, LinearMap.sum_apply, Fintype.sum_prod_type]
    rfl
  · intro a
    change _ ≤ _ * (productForm f v z (star a.val * a.val)).re
    rw [trace_energy_form f v z hz, Complex.ofReal_re]
    exact trace_dominates f v a.val

include hz hc hs in
theorem trace_opposite_action (t : ℝ) (y : H →L[ℂ] H) (hy : y ∈ B.commutant) :
    let U := tracePhase f v B z hz hc hs t
    let V := modularPhase (orbitStandard B v hc hs) t
    star U * y * U = star V * y * V :=
  (unitary_quotient_commutes_iff (trace_phase_unitary f v B z hz hc hs t)
    (modularPhase_unitary _ t) y).mp
    (mem_commutant_iff.mp hy _ (trace_reference_mem f v B z hz hc hs t)).symm

omit [Nontrivial H] in
theorem orbit_action_congr (C : VonNeumannAlgebra H) (he : B = C)
    (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
    (hs : ∀ a ∈ B, a v = 0 → a = 0)
    (hc' : DenseRange (fun a : C.toStarSubalgebra => a.val v))
    (hs' : ∀ a ∈ C, a v = 0 → a = 0) (t : ℝ) :
    modularPhase (orbitStandard B v hc hs) t = modularPhase (orbitStandard C v hc' hs') t := by
  subst C
  rfl

variable {A C : VonNeumannAlgebra H} [Fintype J] [DecidableEq J] [Nonempty J] {N : VonNeumannAlgebra H}
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem trace_quotient_mem (hf : representsFactor A f)
    (hj : representsFactor (A ⊔ N) j) (h : A ≤ N.commutant)
    (hm : A ⊔ N ≤ C.commutant)
    (a : Matrix I I ℂ) (w : Matrix (I × J) (I × J) ℂ)
    (ha : ∀ i k, (star a * a) i k = siteTrace I (single i k 1))
    (hw : ∀ i k, (star w * w) i k = siteTrace (I × J) (single i k 1))
    (hc : DenseRange (fun b : (A ⊔ N ⊔ C).toStarSubalgebra => b.val v))
    (hs : ∀ b ∈ A ⊔ N ⊔ C, b v = 0 → b = 0) (t : ℝ) :
    let U := tracePhase j v (A ⊔ N ⊔ C) w hw hc hs t
    let V := tracePhase f v (A ⊔ (N ⊔ C)) a ha (by rwa [← sup_assoc]) (by rwa [← sup_assoc]) t
    U * star V ∈ N ⊔ C := by
  apply (trace_quotient_mem_iff f v j hf hj h hm a w ha hw hc hs t).mpr
  intro y hy
  have hc' : DenseRange (fun b : (A ⊔ (N ⊔ C)).toStarSubalgebra => b.val v) := by rwa [← sup_assoc]
  have hs' : ∀ b ∈ A ⊔ (N ⊔ C), b v = 0 → b = 0 := by rwa [← sup_assoc]
  have h₁ := trace_opposite_action j v _ w hw hc hs t y hy
  have h₂ := trace_opposite_action f v _ a ha hc' hs' t y (by rwa [← sup_assoc])
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [orbit_action_congr v _ _ (sup_assoc A N C) hc hs hc' hs' t]
end
end Entropy
