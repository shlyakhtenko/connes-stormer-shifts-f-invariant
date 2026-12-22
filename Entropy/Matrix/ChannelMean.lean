import Entropy.Matrix.TensorWord
namespace Entropy
open Finset
open scoped CStarAlgebra
noncomputable section
variable {A B : AlgebraData} {I : Type} [Fintype I] [Nonempty I]
  (u : I → Channel A B)

def channelMeanLinear : A →ₗ[ℂ] B :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, (u i).cp.toLinearMap

omit [Nonempty I] in
theorem channelMeanLinear_apply (x : A) :
    channelMeanLinear u x = (Fintype.card I : ℝ)⁻¹ • ∑ i, u i x := by
  simp only [channelMeanLinear,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

omit [Nonempty I] [Fintype I] in
theorem cp_matrix_sum {k : ℕ} (f : I → CStarMatrix (Fin k) (Fin k) B.carrier)
    (s : Finset I) (x y : Fin k) : (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h,sum_insert h,CStarMatrix.add_apply,ih]

def channelMean : Channel A B where
  cp := {
    toLinearMap := channelMeanLinear u
    map_cstarMatrix_nonneg' := by
      intro k X hX
      have he : X.map (channelMeanLinear u) =
          (Fintype.card I : ℝ)⁻¹ • ∑ i, X.map (u i).cp.toLinearMap := by
        ext x y
        rw [CStarMatrix.smul_apply,cp_matrix_sum]
        exact channelMeanLinear_apply u _
      rw [he]
      exact smul_nonneg (by positivity) (sum_nonneg fun i _ =>
        (u i).cp.map_cstarMatrix_nonneg' k X hX) }
  unital := by
    change channelMeanLinear u 1 = 1
    rw [channelMeanLinear_apply]
    simp only [Channel.unital,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    rw [inv_mul_cancel₀ (by positivity),one_smul]

theorem channelMean_apply (x : A) :
    channelMean u x = (Fintype.card I : ℝ)⁻¹ • ∑ i, u i x := channelMeanLinear_apply u x
end
end Entropy
