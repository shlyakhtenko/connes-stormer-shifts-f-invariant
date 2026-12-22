import Entropy.Channel.Generating
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

namespace Entropy
open Finset
open scoped CStarAlgebra
noncomputable section
variable {A B : AlgebraData}

theorem star_factor {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {x : D} (hx : 0 ≤ x) : ∃ y, x = star y * y :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx

/-- Complete positivity transports Gram matrices to Gram matrices. -/
theorem channel_gram (φ : Channel A B) {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → A) :
    ∃ b : ι → ι → B, ∀ i j, φ (star (a i) * a j) = ∑ k, star (b k i) * b k j := by
  classical
  let k₀ := Classical.arbitrary ι
  let M : CStarMatrix ι ι A := CStarMatrix.ofMatrix
    (Matrix.of fun i j => if i = k₀ then a j else 0)
  have he (i j : ι) : (star M * M) i j = star (a i) * a j := by
    rw [CStarMatrix.mul_apply]
    rw [sum_eq_single_of_mem k₀ (mem_univ _) (by
      intro k _ hk
      rw [CStarMatrix.star_apply]
      change star (if k = k₀ then a i else 0) * (if k = k₀ then a j else 0) = 0
      simp [hk])]
    rw [CStarMatrix.star_apply]
    change star (if k₀ = k₀ then a i else 0) * (if k₀ = k₀ then a j else 0) = _
    simp
  have hp := φ.cp.map_cstarMatrix_nonneg (star M * M) (star_mul_self_nonneg M)
  obtain ⟨N,hN⟩ := star_factor hp
  refine ⟨fun i j => N i j,fun i j => ?_⟩
  rw [← he]
  change ((star M * M).map φ.cp) i j = _
  rw [hN,CStarMatrix.mul_apply]
  simp only [CStarMatrix.star_apply]

theorem channel_star (φ : Channel A B) (x : A) : φ (star x) = star (φ x) := by
  obtain ⟨b,hb⟩ := channel_gram φ (fun i : Bool => if i then x else 1)
  have h := hb true false
  have g := hb false true
  simp only [if_true, Bool.false_eq_true, if_false,star_one,one_mul,mul_one] at h g
  rw [h,g,star_sum]
  simp only [star_mul,star_star]

theorem channel_schwarz (φ : Channel A B) (x : A) :
    star (φ x) * φ x ≤ φ (star x * x) := by
  obtain ⟨b,hb⟩ := channel_gram φ (fun i : Bool => if i then x else 1)
  have h₁ := hb true true
  have h₂ := hb false true
  have h₃ := hb true false
  have h₄ := hb false false
  have he : φ 1 = 1 := φ.unital
  simp only [if_true,Bool.false_eq_true,if_false,star_one,one_mul,mul_one,he,
    channel_star] at h₁ h₂ h₃ h₄
  have h := sum_nonneg (s := univ) fun k _ =>
    star_mul_self_nonneg (b k true - b k false * φ x)
  simp only [star_sub,star_mul,sub_mul,mul_sub,Finset.sum_sub_distrib] at h
  simp only [← mul_assoc,← Finset.sum_mul] at h
  rw [← h₁,← h₃] at h
  simp only [mul_assoc,← Finset.mul_sum] at h
  rw [← h₂] at h
  simp only [← mul_assoc,← h₄,mul_one,sub_self,sub_zero] at h
  exact sub_nonneg.mp h

end
end Entropy
