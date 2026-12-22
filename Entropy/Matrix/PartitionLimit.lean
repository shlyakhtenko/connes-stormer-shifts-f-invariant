import Entropy.Matrix.PartitionChain

namespace Entropy
open VonNeumannAlgebra
noncomputable section
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem matrix_partition_join {C A : VonNeumannAlgebra H} (hc : matrixPartition C)
    (ha : matrixFactor A) (h : C ≤ A.commutant) : matrixPartition (C ⊔ A) := by
  obtain ⟨K,fk,dk,P,B,hb,hp,rfl⟩ := hc
  refine ⟨K,fk,dk,P,B ⊔ A,join_matrix_factor hb ha (le_sup_left.trans h),
    sup_le hp (vn_commute_flip (le_sup_right.trans h)),?_⟩
  exact sup_right_comm _ _ _

theorem partition_limit_sites (W : G → VonNeumannAlgebra H)
    (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    (P : VonNeumannAlgebra H) (hp : partitionLimit P) (U : Set G)
    (h : P ≤ (sitesJoin W U).commutant) : partitionLimit (P ⊔ sitesJoin W U) := by
  classical
  obtain ⟨D,hn,hd,hm,rfl⟩ := hp
  let E := {B : VonNeumannAlgebra H | ∃ C ∈ D, ∃ F : Finset G,
    (↑F : Set G) ⊆ U ∧ C ⊔ sitesJoin W F = B}
  obtain ⟨C,hC⟩ := hn
  refine ⟨E,⟨_,C,hC,∅,by simp,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨X,hX,F,hF,rfl⟩ _ ⟨Y,hY,K,hK,rfl⟩
    obtain ⟨Z,hZ,h₁,h₂⟩ := hd X hX Y hY
    refine ⟨_,⟨Z,hZ,F ∪ K,?_,rfl⟩,sup_le_sup h₁ (sitesJoin_mono W ?_),
      sup_le_sup h₂ (sitesJoin_mono W ?_)⟩
    · rw [Finset.coe_union]; exact Set.union_subset hF hK
    · exact Finset.coe_subset.mpr Finset.subset_union_left
    · exact Finset.coe_subset.mpr Finset.subset_union_right
  · rintro _ ⟨X,hX,F,hF,rfl⟩
    exact matrix_partition_join (hm X hX) (finite_sites_factor W hw hc F)
      ((le_sSup hX).trans (h.trans (vn_commute_mono (sitesJoin_mono W hF))))
  · apply le_antisymm
    · apply sSup_le
      rintro _ ⟨X,hX,F,hF,rfl⟩
      exact sup_le_sup (le_sSup hX) (sitesJoin_mono W hF)
    rw [← sitesJoin_directed]
    apply iSup_le
    intro F
    apply sup_le
    · exact sSup_le fun X hX => le_sup_left.trans
        (le_sSup (show X ⊔ sitesJoin W F.val ∈ E from ⟨X,hX,F.val,F.property,rfl⟩))
    · exact le_sup_right.trans
        (le_sSup (show C ⊔ sitesJoin W F.val ∈ E from ⟨C,hC,F.val,F.property,rfl⟩))

end
end Entropy
