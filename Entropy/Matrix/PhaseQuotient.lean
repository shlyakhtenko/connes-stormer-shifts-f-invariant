import Entropy.Matrix.TracePhaseCentral

namespace Entropy
open VonNeumannAlgebra Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    {A C : VonNeumannAlgebra H} (hf : representsFactor A f) (hm : A ≤ C.commutant)

theorem unitary_quotient_commutes_iff {U V : H →L[ℂ] H}
    (hu : U ∈ unitary (H →L[ℂ] H)) (hv : V ∈ unitary (H →L[ℂ] H)) (y : H →L[ℂ] H) :
    Commute y (U * star V) ↔ star U * y * U = star V * y * V := by
  constructor
  · intro he
    have hh := congrArg (fun x => star U * x * V) he.eq
    simp only [mul_assoc, hv.1, mul_one] at hh
    rw [← mul_assoc (star U) U, hu.1, one_mul, ← mul_assoc, ← mul_assoc] at hh
    exact hh
  · intro he
    have hh := congrArg (fun x => U * x * star V) he
    simp only [mul_assoc, hv.2, mul_one] at hh
    rw [← mul_assoc U (star U), hu.2, one_mul, ← mul_assoc U (star V)] at hh
    exact hh

include hf hm in
theorem quotient_mem_conditioning_iff {U V : H →L[ℂ] H}
    (hu : U ∈ unitary (H →L[ℂ] H)) (hv : V ∈ unitary (H →L[ℂ] H))
    (ha : U ∈ A.commutant) (hb : V ∈ A.commutant) :
    U * star V ∈ C ↔ ∀ y ∈ (A ⊔ C).commutant, star U * y * U = star V * y * V := by
  let B := (A ⊔ C).commutant
  constructor
  · intro hh y hy
    exact (unitary_quotient_commutes_iff hu hv y).mp
      (mem_commutant_iff.mp hy _ ((show C ≤ A ⊔ C from le_sup_right) hh)).symm
  intro hh
  have h₁ : U * star V ∈ A.commutant :=
    A.commutant.mul_mem ha (A.commutant.toStarSubalgebra.star_mem' hb)
  have h₂ : U * star V ∈ B.commutant :=
    mem_commutant_iff.mpr (fun y hy => (unitary_quotient_commutes_iff hu hv y).mpr (hh y hy))
  have he : C = (A ⊔ B).commutant := by
    rw [show A ⊔ B = C.commutant from (relative_commutant_join f hf hm).symm,
      commutant_commutant]
  rw [he]
  exact (vn_commute_flip (show A ⊔ B ≤ (A.commutant ⊓ B.commutant).commutant from
    sup_le (vn_commute_flip inf_le_left) (vn_commute_flip inf_le_right))) (vn_inf_mem h₁ h₂)
variable [Nontrivial H] [Nonempty I] (v : H) [Fintype J] [DecidableEq J] [Nonempty J] {N : VonNeumannAlgebra H}
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem trace_quotient_mem_iff (hf : representsFactor A f)
    (hj : representsFactor (A ⊔ N) j) (h : A ≤ N.commutant)
    (hm : A ⊔ N ≤ C.commutant)
    (a : Matrix I I ℂ) (w : Matrix (I × J) (I × J) ℂ)
    (ha : ∀ i k, (star a * a) i k = siteTrace I (single i k 1))
    (hw : ∀ i k, (star w * w) i k = siteTrace (I × J) (single i k 1))
    (hc : DenseRange (fun b : (A ⊔ N ⊔ C).toStarSubalgebra => b.val v))
    (hs : ∀ b ∈ A ⊔ N ⊔ C, b v = 0 → b = 0) (t : ℝ) :
    let U := tracePhase j v (A ⊔ N ⊔ C) w hw hc hs t
    let V := tracePhase f v (A ⊔ (N ⊔ C)) a ha (by rwa [← sup_assoc]) (by rwa [← sup_assoc]) t
    U * star V ∈ N ⊔ C ↔ ∀ y ∈ (A ⊔ N ⊔ C).commutant, star U * y * U = star V * y * V := by
  intro U V
  have h₁ : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hm)))
  have hc' : DenseRange (fun b : (A ⊔ (N ⊔ C)).toStarSubalgebra => b.val v) := by rwa [← sup_assoc]
  have hs' : ∀ b ∈ A ⊔ (N ⊔ C), b v = 0 → b = 0 := by rwa [← sup_assoc]
  have hu : U ∈ A.commutant := vn_commute_mono (show A ≤ A ⊔ N from le_sup_left)
    (trace_phase_commutant v j hj hm w hw hc hs t)
  have hv : V ∈ A.commutant := trace_phase_commutant v f hf h₁ a ha hc' hs' t
  rw [quotient_mem_conditioning_iff f hf h₁ (trace_phase_unitary j v _ w hw hc hs t)
    (trace_phase_unitary f v _ a ha hc' hs' t) hu hv]
  rw [show (A ⊔ (N ⊔ C)).commutant = (A ⊔ N ⊔ C).commutant by rw [sup_assoc]]

end
end Entropy
