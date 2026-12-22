import Entropy.Matrix.MatrixReference
import Entropy.Matrix.TraceCoordinates

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open scoped Kronecker
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hg : representsFactor N g)
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hj : representsFactor (A ⊔ N) j) (ht : ∀ X Y, j (X ⊗ₖ Y) = f X * g Y)
  (v : H) (hv : ‖v‖ = 1)

include ht in
omit [Nonempty I] [Nonempty J] in
theorem joint_site_unit (i k : I) (a b : J) :
    siteUnit j (i,a) (k,b) = siteUnit f i k * siteUnit g a b := by
  have he := ht (single i k 1) (single a b 1)
  rw [single_kronecker_single,one_mul] at he
  exact he

include ht in
omit [Nonempty I] [Nonempty J] in
theorem joint_site_mass (a : J) : ∑ i, siteMass j v (i,a) = siteMass g v a := by
  simp only [siteMass,joint_site_unit f g j ht,ContinuousLinearMap.mul_apply]
  exact row_decomposition f _

include ht in
omit [Nonempty I] [Nonempty J] in
theorem joint_site_support (p : I × J) (hp : 0 < siteMass j v p) :
    0 < siteMass g v p.2 := by
  rw [← joint_site_mass f g j ht v]
  exact hp.trans_le (single_le_sum (f := fun i => siteMass j v (i,p.2))
    (fun _ _ => sq_nonneg _) (mem_univ p.1))

include ht hv in
omit [Nonempty J] in
theorem joint_log_sum :
    ∑ p, siteMass j v p * Real.log (siteMass g v p.2 / Fintype.card I) =
      -spectralSum (siteMass g v) - Real.log (Fintype.card I) := by
  have he (a : J) :
      (∑ i, siteMass j v (i,a) * Real.log (siteMass g v a / Fintype.card I)) =
        -Real.negMulLog (siteMass g v a) - siteMass g v a * Real.log (Fintype.card I) := by
    rw [← Finset.sum_mul,joint_site_mass f g j ht v]
    by_cases hh : siteMass g v a = 0
    · simp [hh]
    rw [Real.log_div hh (by positivity),Real.negMulLog]
    ring
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.sum_mul,
    mass_sum g v hv,one_mul,spectralSum]

end
end Entropy
