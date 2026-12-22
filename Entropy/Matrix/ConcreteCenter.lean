import Entropy.Matrix.PinchedModel
import Entropy.Channel.Value

namespace Entropy
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H)

def vnCenter : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    ((N : Set (H →L[ℂ] H)) ∪ (N.commutant : Set (H →L[ℂ] H)))
  centralizer_centralizer' := by simp

theorem vnCenter_iff (a : H →L[ℂ] H) :
    a ∈ vnCenter N ↔ a ∈ N ∧ ∀ b ∈ N, Commute a b := by
  change a ∈ StarSubalgebra.centralizer ℂ
    ((N : Set (H →L[ℂ] H)) ∪ (N.commutant : Set (H →L[ℂ] H))) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  have he : a ∈ N ↔ ∀ b ∈ N.commutant, b * a = a * b := by
    rw [← VonNeumannAlgebra.mem_commutant_iff,VonNeumannAlgebra.commutant_commutant]
  rw [he]
  constructor
  · exact fun h => ⟨fun b hb => (h b (.inr hb)).1,
      fun b hb => (h b (.inl hb)).1.symm⟩
  · rintro ⟨h,k⟩ b (hb|hb)
    · exact ⟨(k b hb).symm.eq,(k _ (N.toStarSubalgebra.star_mem' hb)).symm.eq⟩
    · exact ⟨h b hb,h _ (N.commutant.toStarSubalgebra.star_mem' hb)⟩

def centerEmbedding : (vnData (vnCenter N)).carrier →⋆ₐ[ℂ] (vnData N).carrier :=
  (vnCenter N).toStarSubalgebra.subtype.codRestrict _
    (fun a => ((vnCenter_iff N _).mp a.property).1)

theorem center_normal (x : vectorSpacePredual N) :
    ∃ y : vectorSpacePredual (vnCenter N), ∀ z : vnData (vnCenter N),
      (concretePredual N).symm (centerEmbedding N z) x =
        (concretePredual (vnCenter N)).symm z y := by
  let f : (vnCenter N).toStarSubalgebra →L[ℂ] N.toStarSubalgebra :=
    ⟨(centerEmbedding N).toAlgHom.toLinearMap,show Continuous (centerEmbedding N) by fun_prop⟩
  let L : StrongDual ℂ N.toStarSubalgebra →L[ℂ] StrongDual ℂ (vnCenter N).toStarSubalgebra :=
    f.precomp ℂ
  have h : vectorSpacePredual N ≤ (vectorSpacePredual (vnCenter N)).comap L.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨u,v⟩,rfl⟩
      exact (preVector (vnCenter N) u v).property
    · exact (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  exact ⟨⟨L x.val,h x.property⟩,fun _ => rfl⟩

end
end Entropy
