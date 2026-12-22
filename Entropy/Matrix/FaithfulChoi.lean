import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Entropy.Matrix.GramChannel
namespace Entropy
open Finset
open scoped ComplexOrder CStarAlgebra
noncomputable section
variable {M : AlgebraData} {I : Type} [Fintype I] [DecidableEq I]
  (ρ : M.carrier →ₚ[ℂ] ℂ) (hf : ∀ a : M, ρ (star a * a) = 0 → a = 0)
local notation "C" => CStarMatrix I I M.carrier

include hf in
theorem faithful_diagonal (A : C) (ha : 0 ≤ A) (h : ∀ i, ρ (A i i) ≤ 0) : A = 0 := by
  obtain ⟨B,rfl⟩ := star_factor ha
  suffices B = 0 by rw [this,mul_zero]
  apply CStarMatrix.ext
  intro j i
  apply hf
  have b := h i
  rw [CStarMatrix.mul_apply,map_sum] at b
  simp only [CStarMatrix.star_apply] at b
  have hp (k : I) (_ : k ∈ univ) : 0 ≤ ρ (star (B k i) * B k i) :=
    ρ.map_nonneg (star_mul_self_nonneg _)
  exact (sum_eq_zero_iff_of_nonneg hp).mp (le_antisymm b (sum_nonneg hp)) j (mem_univ _)

theorem positive_of_no_negative_corner {D : Type*} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] (A : D) (ha : IsSelfAdjoint A)
    (h : ∀ B P : D, 0 ≤ P → star B * A * B = -P → P = 0) : 0 ≤ A := by
  let N := A⁻
  have hn : 0 ≤ N := CFC.negPart_nonneg A
  have hs := hn.isSelfAdjoint.star_eq
  have he : star N * A * N = -(N * N * N) := by
    calc
      _ = N * (A⁺ - N) * N := by rw [hs,show A⁺ - N = A from CFC.posPart_sub_negPart A ha]
      _ = _ := by rw [mul_sub,show N * A⁺ = 0 from CFC.negPart_mul_posPart A,zero_sub,neg_mul]
  have hz : N * N * N = 0 := by
    apply h N _ _ he
    obtain ⟨y,hy⟩ := star_factor hn
    have e : N * N * N = star (y * N) * (y * N) := by
      rw [star_mul,hs,← mul_assoc, mul_assoc N (star y),← hy]
    rw [e]
    exact star_mul_self_nonneg _
  apply (CFC.negPart_eq_zero_iff A ha).mp
  apply (CStarRing.star_mul_self_eq_zero_iff N).mp
  rw [hs]
  apply (CStarRing.star_mul_self_eq_zero_iff (N*N)).mp
  rw [star_mul,hs,← mul_assoc,hz,zero_mul]

include hf in
theorem faithful_choi (A : C) (ha : IsSelfAdjoint A)
    (h : ∀ a : I → M, 0 ≤ ∑ i, ∑ j, ρ (star (a i) * A i j * a j)) : 0 ≤ A := by
  have aux (B : C) (i : I) : 0 ≤ ρ ((star B * A * B) i i) := by
    simp only [CStarMatrix.mul_apply,CStarMatrix.star_apply,Finset.sum_mul,map_sum]
    rw [sum_comm]
    exact h (fun j => B j i)
  apply positive_of_no_negative_corner A ha
  intro N P hp he
  apply faithful_diagonal (M := M) ρ hf _ hp
  intro i
  have e := aux N i
  rw [he] at e
  change 0 ≤ ρ (-(P i i)) at e
  rwa [map_neg,neg_nonneg] at e
end
end Entropy
