import Entropy.Matrix.IndependentChain

namespace Entropy
open Matrix VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (v : H) (hv : ‖v‖ = 1) {A N C : VonNeumannAlgebra H}
  (hm : matrixFactor A) (hn : matrixFactor N) (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant)

include hv hm hn h hc in
theorem factor_chain_independent (hi : independentSites v N C) :
    factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C) := by
  obtain ⟨I,fi,di,ni,f,hf⟩ := hm
  obtain ⟨J,fj,dj,nj,g,hg⟩ := hn
  let D := vectorDensity g v hv
  let e := (Unitary.conjStarAlgAut ℂ (Matrix J J ℂ) (eigenRotation D)).symm
  let b := rechart g e
  have hb : representsFactor N b := rechart_factor g hg e
  have he (i k : J) : vecForm v (siteUnit b i k) =
      if i = k then (weights D i : ℂ) else 0 := rotated_unit g v hv i k
  have hw : siteMass b v = weights D := by
    funext i
    apply Complex.ofReal_injective
    rw [← mass_form,he,if_pos rfl]
  have hz (i k : J) (hik : i ≠ k) : vecForm v (siteUnit b i k) = 0 := by rw [he,if_neg hik]
  obtain ⟨j,hj,ht⟩ := commuting_join h f b hf hb
  have ha : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  have hN : N ≤ C.commutant := le_sup_right.trans hc
  rw [factor_entropy_eq j hj v hv hc,factor_entropy_eq g hg v hv hN,
    factor_entropy_eq f hf v hv ha,(conditional_upper_iff g hg v hv hN).2.mpr hi,
    independent_chain_diagonal f hf b hb j hj ht v hv h hc hi hz,hw]
  rfl

include hv hm hn h hc in
theorem factor_chain_independent_dual (hi : independentSites v A (A ⊔ N ⊔ C).commutant) :
    factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C) := by
  have hd : N ⊔ A ≤ (A ⊔ N ⊔ C).commutant.commutant := by
    rw [commutant_commutant,sup_comm N A]
    exact le_sup_left
  have he := chain_defect_dual v hv hm hn h hc
  dsimp only at he
  rw [factor_chain_independent v hv hn hm (vn_commute_flip h) hd hi,sub_self,neg_zero] at he
  exact sub_eq_zero.mp he

end
end Entropy
