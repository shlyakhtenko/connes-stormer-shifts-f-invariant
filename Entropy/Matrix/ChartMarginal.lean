import Entropy.Matrix.OppositeSites
import Entropy.Matrix.CoupledShift

namespace Entropy
open Matrix MulOpposite VonNeumannAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T : AlgebraData} (S : TensorSystem G T)
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (H →L[ℂ] H))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

omit [Nonempty I] in
theorem right_full (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
    (hj : ∀ A, (j A).range = (S.incl A).range) :
    sitesJoin (rightSites S Y b) Set.univ = normalClosure Y := by
  have hYc : Continuous (fun y : T => Y (op y)) :=
    (show Continuous Y from by fun_prop).comp continuous_op
  have h := (block_exhaustion S j hj Y (fun y => Y (op y)) hYc (by
    ext x
    exact ⟨fun ⟨a,ha⟩ => ⟨op a,ha⟩,fun ⟨a,ha⟩ => ⟨unop a,ha⟩⟩)
    (fun A => transposedBlock Y (j A)) (by
      intro A
      ext x
      constructor
      · rintro ⟨E,rfl⟩
        exact ⟨Eᵀ,rfl⟩
      · rintro ⟨E,rfl⟩
        refine ⟨Eᵀ,?_⟩
        change Y (op (j A Eᵀᵀ)) = Y (op (j A E))
        rw [transpose_transpose])).2
  apply le_antisymm
  · apply (sitesJoin_le _).mpr
    intro i _ x hx
    obtain ⟨a,rfl⟩ := ((right_site_image S Y b).local_range i x).mp hx
    exact normalClosure_contains Y _
  rw [← h]
  apply sSup_le
  rintro _ ⟨A,rfl⟩
  change representedBlock (transposedBlock Y (j A)) ≤ _
  rw [← right_block_join S Y b A (j A) (hj A)]
  exact sitesJoin_mono _ (Set.subset_univ _)

theorem represented_entropy [Nontrivial H] (v : H) (hv : ‖v‖ = 1)
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    factorEntropy v (representedBlock f) ⊥ = vonEntropy (vectorDensity f v hv) :=
  have h : representedBlock f ≤ (⊥ : VonNeumannAlgebra H).commutant := vn_commute_flip bot_le
  (factor_entropy_eq f (represented_block f) v hv h).trans
    ((conditional_upper_iff f (represented_block f) v hv h).2.mpr (independent_scalar v hv _))

end
end Entropy
