import Entropy.Matrix.PartitionExchange
import Entropy.Matrix.MatrixDifference

namespace Entropy
open Matrix VonNeumannAlgebra
open scoped Kronecker InnerProductSpace
noncomputable section
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  {A B : VonNeumannAlgebra H} (v : H) (hv : ‖v‖ = 1)
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

include hv in
omit [Nontrivial H] in
theorem vector_density_eval (X : Matrix I I ℂ) :
    ((vectorDensity f v hv).matrix * X).trace = ⟪v,f X v⟫_ℂ :=
  (state_matrix_trace ((vecForm v).comp f.toLinearMap) X).symm

include hv in
theorem finite_conditioning (hf : representsFactor A f) (hg : representsFactor B g)
    (hc : A ≤ B.commutant) (D : Density (I × J))
    (hD : ∀ X Y, (D.matrix * (X ⊗ₖ Y)).trace = ⟪v,f X (g Y v)⟫_ℂ) :
    factorEntropy v A B = vonEntropy D - vonEntropy (marginalB D) ∧
    factorEntropy v B A = vonEntropy D - vonEntropy (marginalA D) := by
  obtain ⟨j,hj,ht⟩ := commuting_join hc f g hf hg
  have hd : vectorDensity j v hv = D := by
    apply joint_trace_ext
    intro X Y
    rw [vector_density_eval,ht,ContinuousLinearMap.mul_apply,hD]
  have ha : vectorDensity f v hv = marginalA D := by
    apply density_ext
    ext i k
    have he := hD (single k i 1) 1
    rw [trace_localA,map_one,ContinuousLinearMap.one_apply,← vector_density_eval v hv,
      trace_mul_single,trace_mul_single] at he
    simpa using he.symm
  have hb : vectorDensity g v hv = marginalB D := by
    apply density_ext
    ext i k
    have he := hD 1 (single k i 1)
    rw [trace_localB,map_one,ContinuousLinearMap.one_apply,← vector_density_eval v hv,
      trace_mul_single,trace_mul_single] at he
    simpa using he.symm
  have hj' : representsFactor (B ⊔ A) j := by rw [sup_comm]; exact hj
  have h := vn_commute_flip hc
  rw [factor_entropy_eq f hf v hv hc,factor_entropy_eq g hg v hv h]
  unfold traceConditional
  rw [matrix_divergence_difference f hf g hg v hv hc j hj,
      matrix_divergence_difference g hg f hf v hv h j hj',sup_comm B A,
      matrix_divergence j hj v hv,matrix_divergence f hf v hv,matrix_divergence g hg v hv,
      hd,ha,hb,Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  constructor <;> ring

end
end Entropy
