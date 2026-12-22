import Entropy.Matrix.ChainDualBound

namespace Entropy
open VonNeumannAlgebra
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def operatorsCommutant (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ S
  centralizer_centralizer' := by simp

def generatedVN (S : Set (H →L[ℂ] H)) := (operatorsCommutant S).commutant

theorem subset_generatedVN (S : Set (H →L[ℂ] H)) : S ⊆ (generatedVN S : Set (H →L[ℂ] H)) := by
  intro x hx
  apply mem_commutant_iff.mpr
  intro y hy
  change y ∈ StarSubalgebra.centralizer ℂ S at hy
  rw [StarSubalgebra.mem_centralizer_iff] at hy
  exact (hy x hx).1.symm

theorem generatedVN_le {S : Set (H →L[ℂ] H)} {C : VonNeumannAlgebra H}
    (h : S ⊆ (C : Set (H →L[ℂ] H))) : generatedVN S ≤ C := by
  have he : C.commutant ≤ operatorsCommutant S := by
    intro y hy
    change y ∈ StarSubalgebra.centralizer ℂ S
    rw [StarSubalgebra.mem_centralizer_iff]
    intro x hx
    exact ⟨mem_commutant_iff.mp hy x (h hx),
      mem_commutant_iff.mp hy (star x) (C.toStarSubalgebra.star_mem' (h hx))⟩
  exact (vn_commute_mono he).trans (commutant_commutant C).le

def generatedPieces (C : VonNeumannAlgebra H) :=
  {L : VonNeumannAlgebra H | ∃ S : Set (H →L[ℂ] H),
    S.Finite ∧ S ⊆ (C : Set (H →L[ℂ] H)) ∧ generatedVN S = L}

theorem generated_pieces_directed (C : VonNeumannAlgebra H) :
    (generatedPieces C).Nonempty ∧ DirectedOn (· ≤ ·) (generatedPieces C) ∧
      sSup (generatedPieces C) = C := by
  refine ⟨⟨_,∅,Set.finite_empty,Set.empty_subset _,rfl⟩,?_,?_⟩
  · rintro _ ⟨S,hS,hs,rfl⟩ _ ⟨T,hT,ht,rfl⟩
    refine ⟨_,⟨S ∪ T,hS.union hT,Set.union_subset hs ht,rfl⟩,?_,?_⟩
    · exact generatedVN_le (Set.subset_union_left.trans (subset_generatedVN _))
    exact generatedVN_le (Set.subset_union_right.trans (subset_generatedVN _))
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨S,_,hs,rfl⟩
    exact generatedVN_le hs
  intro x hx
  have hm : generatedVN {x} ∈ generatedPieces C :=
    ⟨{x},Set.finite_singleton x,Set.singleton_subset_iff.mpr hx,rfl⟩
  exact le_sSup hm (subset_generatedVN _ (Set.mem_singleton x))

variable [Nontrivial H] (v : H) (hv : ‖v‖ = 1)

def FiniteChainBound : Prop :=
  ∀ (A N : VonNeumannAlgebra H), matrixFactor A → matrixFactor N → A ≤ N.commutant →
    ∀ S : Set (H →L[ℂ] H), S.Finite → A ⊔ N ≤ (generatedVN S).commutant →
      ChainUpper v A N (generatedVN S)

include hv in
theorem chain_upper_of_finite (hp : FiniteChainBound v)
    {A N C : VonNeumannAlgebra H} (hm : matrixFactor A) (hn : matrixFactor N)
    (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant) : ChainUpper v A N C := by
  obtain ⟨hne,hd,he⟩ := generated_pieces_directed C
  rw [← he]
  apply chain_upper_directed v hv hm hn h _ hne hd (by rwa [he])
  rintro _ ⟨S,hs,hS,rfl⟩
  exact hp A N hm hn h S hs (hc.trans (vn_commute_mono (generatedVN_le hS)))

include hv in
theorem chain_iff_finite_bound :
    (∀ (A N C : VonNeumannAlgebra H), matrixFactor A → matrixFactor N →
      A ≤ N.commutant → A ⊔ N ≤ C.commutant →
      factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C)) ↔
      FiniteChainBound v := by
  constructor
  · exact fun h A N hm hn hc S _ hj => (h A N _ hm hn hc hj).le
  intro hp A N C hm hn h hc
  apply chain_from_two_bounds v hv hm hn h hc (chain_upper_of_finite v hv hp hm hn h hc)
  apply chain_upper_of_finite v hv hp hn hm (vn_commute_flip h)
  rw [commutant_commutant,sup_comm N A]
  exact le_sup_left

end
end Entropy
