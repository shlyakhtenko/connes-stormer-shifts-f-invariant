import Entropy.Matrix.MatrixJoin

namespace Entropy
open Matrix Finset VonNeumannAlgebra
noncomputable section
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def matrixFactor (N : VonNeumannAlgebra H) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)), representsFactor N f

theorem factor_coordinates [Nontrivial H] {N : VonNeumannAlgebra H} (hn : matrixFactor N) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I),
      Nonempty (Matrix I I ℂ ≃⋆ₐ[ℂ] N.toStarSubalgebra) := by
  obtain ⟨I,fi,di,ni,f,hf⟩ := hn
  let b := f.codRestrict N.toStarSubalgebra (fun x => (hf _).mpr ⟨x,rfl⟩)
  have hi : Function.Injective f := RingHom.injective f.toRingHom
  have hb : Function.Bijective b := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
    intro a
    obtain ⟨x,h⟩ := (hf _).mp a.property
    exact ⟨x,Subtype.ext h⟩
  exact ⟨I,fi,di,ni,⟨StarAlgEquiv.ofBijective b hb⟩⟩

theorem scalar_matrix_factor : matrixFactor (⊥ : VonNeumannAlgebra H) := by
  let f : Matrix Unit Unit ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) := {
    toFun := fun X => algebraMap ℂ (H →L[ℂ] H) (X () ())
    map_zero' := by simp
    map_one' := by simp
    map_add' := by intros; simp
    map_mul' := by intros; simp [Matrix.mul_apply]
    commutes' := by intro c; simp [Algebra.algebraMap_eq_smul_one]
    map_star' := by intro X; simp [Algebra.algebraMap_eq_smul_one] }
  refine ⟨Unit,inferInstance,inferInstance,inferInstance,f,?_⟩
  intro a
  constructor
  · intro ha
    exact (finite_representation_closed (M := fullMatrix Unit) f _).mp
      ((show (⊥ : VonNeumannAlgebra H) ≤ normalClosure (M := fullMatrix Unit) f from bot_le) ha)
  · rintro ⟨X,rfl⟩
    exact (⊥ : VonNeumannAlgebra H).toStarSubalgebra.algebraMap_mem _

theorem join_matrix_factor {N L : VonNeumannAlgebra H} (hn : matrixFactor N) (hl : matrixFactor L)
    (hc : N ≤ L.commutant) : matrixFactor (N ⊔ L) := by
  obtain ⟨I,fi,di,ni,f,hf⟩ := hn
  obtain ⟨K,fk,dk,nk,g,hg⟩ := hl
  obtain ⟨j,hj,_⟩ := commuting_join hc f g hf hg
  exact ⟨I × K,inferInstance,inferInstance,inferInstance,j,hj⟩

theorem finite_sites_factor (W : G → VonNeumannAlgebra H) (hw : ∀ i, matrixFactor (W i))
    (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant) (A : Finset G) :
    matrixFactor (sitesJoin W A) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [coe_empty,sitesJoin_empty]; exact scalar_matrix_factor
  | @insert i A hi ih =>
    have he : sitesJoin W {i} = W i := by simp [sitesJoin]
    rw [coe_insert,← Set.singleton_union,sitesJoin_union]
    apply join_matrix_factor (he.symm ▸ hw i) ih
    exact sitesJoin_commute W hc (Set.disjoint_singleton_left.mpr hi)

end
end Entropy
