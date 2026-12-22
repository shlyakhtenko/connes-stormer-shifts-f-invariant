import Entropy.Matrix.MarginalCovariance
namespace Entropy
open TopologicalSpace MulOpposite
noncomputable section
variable {G : Type} [Group G] [Countable G] {A B : AlgebraData}

theorem tensor_separable (S : TensorSystem G A) : SeparableSpace A := by
  have h : IsSeparable (⋃ U, Set.range (S.incl U)) := by
    apply isSeparable_iUnion.mpr
    intro U
    exact isSeparable_range (by fun_prop)
  rw [← isSeparable_univ_iff,← S.dense.closure_eq]
  exact h.closure

theorem joint_second_countable (S : TensorSystem G A) (T : TensorSystem G B)
    {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (X : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (Y : (oppositeData B).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
    (Ω : L) (hd : Dense (Submodule.span ℂ {z | ∃ a, ∃ b, Y b (X a Ω) = z} : Set L)) :
    SecondCountableTopology L := by
  letI := tensor_separable S
  letI := tensor_separable T
  have h : IsSeparable (Set.range (fun x : A × B => Y (op x.2) (X x.1 Ω))) :=
    isSeparable_range (by fun_prop)
  letI : SeparableSpace L := by
    rw [← isSeparable_univ_iff,← hd.closure_eq]
    apply IsSeparable.closure
    apply IsSeparable.span
    apply h.mono
    rintro _ ⟨a,b,rfl⟩
    exact ⟨(a,unop b),rfl⟩
  exact UniformSpace.secondCountable_of_separable L
end
end Entropy
