import Entropy.Matrix.FiniteAlgebra

namespace Entropy
open Matrix Finset
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {d : κ → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
  {A : AlgebraData} (e : A ≃ₐ[ℂ] ∀ a, Matrix (d a) (d a) ℂ)

omit [Fintype κ] in
theorem summand_columns (a : κ) :
    ∃ v : d a → A, (∀ x : d a → ℂ, (∑ i, x i • v i) = 0 → x = 0) ∧
      ∀ y i, y * v i = ∑ j, e y a j i • v j := by
  let t := Classical.arbitrary (d a)
  let u := fun i : d a => (Pi.single a (single i t (1 : ℂ)) : ∀ a, Matrix (d a) (d a) ℂ)
  refine ⟨fun i => e.symm (u i),?_,?_⟩
  · intro x hx
    have hy := congrArg e hx
    simp only [map_sum,map_smul,AlgEquiv.apply_symm_apply,map_zero] at hy
    funext i
    have h := congrArg (fun X : ∀ a, Matrix (d a) (d a) ℂ => X a i t) hy
    simpa [u,Finset.sum_apply,Matrix.sum_apply,Matrix.single_apply] using h
  · intro y i
    apply e.injective
    simp only [map_mul,map_sum,map_smul,AlgEquiv.apply_symm_apply]
    funext b
    by_cases h : b = a
    · subst b
      ext j k
      by_cases hk : k = t
      · subst k
        simp [u,Finset.sum_apply,Matrix.sum_apply,Matrix.mul_single_apply_same,Matrix.single_apply]
      · simp [u,Finset.sum_apply,Matrix.sum_apply,Matrix.mul_apply,Ne.symm hk]
    · simp [u,Finset.sum_apply,Pi.single_eq_of_ne h]

end
end Entropy
