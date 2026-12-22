import Entropy.Matrix.ArakiDirected

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (v : H) (hv : ‖v‖ = 1) {A N C : VonNeumannAlgebra H}

/-- The one-sided chain inequality for an ordered pair of matrix factors. -/
def ChainUpper (A N C : VonNeumannAlgebra H) :=
  factorEntropy v (A ⊔ N) C ≤ factorEntropy v N C + factorEntropy v A (N ⊔ C)

include hv in
theorem chain_defect_dual (hm : matrixFactor A) (hn : matrixFactor N)
    (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant) :
    let D := (A ⊔ N ⊔ C).commutant
    factorEntropy v (A ⊔ N) C - (factorEntropy v N C + factorEntropy v A (N ⊔ C)) =
      -(factorEntropy v (N ⊔ A) D - (factorEntropy v A D + factorEntropy v N (A ⊔ D))) := by
  intro D
  have ha : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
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
  rw [sup_comm N A]
  unfold D at *
  linarith

include hv in
theorem chain_from_two_bounds (hm : matrixFactor A) (hn : matrixFactor N)
    (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant)
    (hp : ChainUpper v A N C) (hq : ChainUpper v N A (A ⊔ N ⊔ C).commutant) :
    factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C) := by
  have he := chain_defect_dual v hv hm hn h hc
  dsimp only at he
  unfold ChainUpper at hp hq
  linarith

include hv in
theorem chain_upper_directed (hm : matrixFactor A) (hn : matrixFactor N)
    (h : A ≤ N.commutant) (D : Set (VonNeumannAlgebra H))
    (hne : D.Nonempty) (hd : DirectedOn (· ≤ ·) D)
    (hc : A ⊔ N ≤ (sSup D).commutant)
    (hp : ∀ L ∈ D, ChainUpper v A N L) : ChainUpper v A N (sSup D) := by
  obtain ⟨I,fi,di,ni,f,hf⟩ := hm
  obtain ⟨J,fj,dj,nj,g,hg⟩ := hn
  obtain ⟨j,hj,_⟩ := commuting_join h f g hf hg
  have he (L : VonNeumannAlgebra H) (hl : A ⊔ N ≤ L.commutant) :
      ChainUpper v A N L ↔ traceConditional j v (A ⊔ N) L ≤
        traceConditional g v N L + traceConditional f v A (N ⊔ L) := by
    have ha : A ≤ (N ⊔ L).commutant :=
      vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hl)))
    rw [ChainUpper,factor_entropy_eq j hj v hv hl,
      factor_entropy_eq g hg v hv (le_sup_right.trans hl),factor_entropy_eq f hf v hv ha]
  apply (he _ hc).mpr
  have h₂ := directed_add_glb hd (directed_conditional g v D hne hd hv N)
    (directed_join_glb f v hv D hne hd A N)
    (fun _ _ hle => trace_conditional_anti g v hv N hle)
    (fun _ _ hle => trace_conditional_anti f v hv A (sup_le_sup le_rfl hle))
  apply h₂.2
  rintro _ ⟨L,hl,rfl⟩
  exact (trace_conditional_anti j v hv _ (le_sSup hl)).trans
    ((he L (hc.trans (vn_commute_mono (le_sSup hl)))).mp (hp L hl))

end
end Entropy
