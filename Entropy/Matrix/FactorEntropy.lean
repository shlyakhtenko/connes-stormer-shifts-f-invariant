import Entropy.Matrix.ConditionalCoordinates

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


variable [Nontrivial H] [Nonempty I] (v : H) (hv : ‖v‖ = 1)

open scoped Classical

def factorEntropy (v : H) (A N : VonNeumannAlgebra H) : ℝ :=
  sSup {c | ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)), representsFactor A g ∧ c = traceConditional g v A N}

include hf hv in
theorem factor_entropy_eq (h : A ≤ N.commutant) :
    factorEntropy v A N = traceConditional f v A N := by
  unfold factorEntropy
  convert csSup_singleton (traceConditional f v A N) using 1
  congr 1
  ext c
  constructor
  · rintro ⟨J,fj,dj,nj,g,hg,rfl⟩
    exact same_conditional g hg f hf v hv h
  · intro hc
    exact ⟨I,inferInstance,inferInstance,inferInstance,f,hf,hc⟩

include hv in
theorem factor_dual (hm : matrixFactor A) (h : A ≤ N.commutant) :
    factorEntropy v A N + factorEntropy v A (A ⊔ N).commutant = 0 := by
  obtain ⟨J,fj,dj,nj,g,hg⟩ := hm
  have he : A ≤ (A ⊔ N).commutant.commutant := by rw [commutant_commutant]; exact le_sup_left
  rw [factor_entropy_eq g hg v hv h,factor_entropy_eq g hg v hv he]
  exact trace_duality g hg v hv h

include hv in
theorem factor_chain (hm : matrixFactor A) (hn : matrixFactor N) (h : A ≤ N.commutant)
    {C : VonNeumannAlgebra H} (hp : partitionLimit C) (hc : A ⊔ N ≤ C.commutant) :
    factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C) := by
  obtain ⟨I',fi,di,ni,b,hb⟩ := hm
  obtain ⟨J,fj,dj,nj,g,hg⟩ := hn
  obtain ⟨j,hj,_⟩ := commuting_join h b g hb hg
  have ha : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  rw [factor_entropy_eq j hj v hv hc,factor_entropy_eq g hg v hv (le_sup_right.trans hc),
    factor_entropy_eq b hb v hv ha]
  exact partition_limit_chain b hb g hg j hj v hv h C hp hc

end
end Entropy
