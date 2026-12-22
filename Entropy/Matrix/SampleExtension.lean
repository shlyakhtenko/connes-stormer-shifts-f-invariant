import Entropy.Matrix.SampleMerge

namespace Entropy
open Matrix Finset
noncomputable section
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I] [DecidableEq G] [Group G]
  {T : AlgebraData} [Nontrivial T] (S : TensorSystem G T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (s : I → I)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) =
    tensorWord (localUnits S.site S.commute (baseHom S b)) i k)

include hj in
theorem sample_extension :
    ∃ Q : Channel T T, ∀ A X, Q (j A X) = j A (sampleDiagonal (labels s) X) := by
  let u := fun A => (homChannel (A := fullMatrix (Config A I)) (B := T) (j A)).comp
    (sampleDiagonal (labels s))
  obtain ⟨Q,hQ⟩ := word_channel_extension S b u (fun h e i k =>
    sample_compatible s h e j _ hj i k)
  refine ⟨Q,fun A X => ?_⟩
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add a b ha hb => simp only [map_add,ha,hb]
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,map_smul,map_smul,hj,hQ]
    rfl

end
end Entropy
