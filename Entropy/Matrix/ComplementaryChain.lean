import Entropy.Matrix.FactorEntropy

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


variable [Nontrivial H] [Nonempty I] (v : H) (hv : ‖v‖ = 1)


include hv in
theorem complementary_chain (hm : matrixFactor A) (hn : matrixFactor N) (h : A ≤ N.commutant)
    {C : VonNeumannAlgebra H} (hp : partitionLimit (A ⊔ N ⊔ C).commutant)
    (hc : A ⊔ N ≤ C.commutant) :
    factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C) := by
  let D := (A ⊔ N ⊔ C).commutant
  have ha : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  have hd : N ⊔ A ≤ D.commutant := by
    unfold D
    rw [commutant_commutant,sup_comm N A]
    exact le_sup_left
  have he := factor_chain v hv hn hm (vn_commute_flip h) hp hd
  rw [sup_comm N A] at he
  have hm' := hm
  obtain ⟨J,fj,dj,nj,g,hg⟩ := hm'
  have hu : (N ⊔ C).commutant = A ⊔ D := by
    unfold D
    rw [sup_assoc,← relative_commutant_join g hg ha]
  have h₁ := factor_dual v hv (join_matrix_factor hm hn h) hc
  have h₂ := factor_dual v hv hm ha
  have h₃ := factor_dual v hv hn (le_sup_right.trans hc)
  rw [hu] at h₃
  rw [← sup_assoc] at h₂
  unfold D at *
  linarith

end
end Entropy
