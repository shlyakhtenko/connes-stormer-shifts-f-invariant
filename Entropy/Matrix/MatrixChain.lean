import Entropy.Matrix.MatrixDifference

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

variable (h : A ≤ N.commutant)

include hf hg hj hv h in
theorem matrix_chain (C : VonNeumannAlgebra H) (hm : matrixFactor C)
    (hc : A ⊔ N ≤ C.commutant) :
    traceConditional j v (A ⊔ N) C =
      traceConditional g v N C + traceConditional f v A (N ⊔ C) := by
  obtain ⟨K,fk,dk,nk,b,hb⟩ := hm
  have hn : N ≤ C.commutant := le_sup_right.trans hc
  have ha : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  obtain ⟨m,hm,_⟩ := commuting_join hn g b hg hb
  obtain ⟨l,hl,_⟩ := commuting_join hc j b hj hb
  have hl' : representsFactor (A ⊔ (N ⊔ C)) l := by rw [← sup_assoc]; exact hl
  have hd := matrix_divergence_difference f hf m hm v hv ha l hl'
  rw [← sup_assoc] at hd
  unfold traceConditional
  rw [← sup_assoc,matrix_divergence_difference j hj b hb v hv hc l hl,
    matrix_divergence_difference g hg b hb v hv hn m hm,hd,Fintype.card_prod,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]
  ring

end
end Entropy
