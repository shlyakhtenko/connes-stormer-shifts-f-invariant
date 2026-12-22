import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace Entropy
open Finset Matrix Real
open scoped ComplexOrder
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def spectralSum (p : ι → ℝ) : ℝ := ∑ i, negMulLog (p i)

theorem spectral_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    0 ≤ spectralSum p := by
  apply sum_nonneg
  intro i _
  exact negMulLog_nonneg (hp i)
    ((single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)).trans ht.le)

theorem spectral_upper {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    spectralSum p ≤ log (Fintype.card ι) := by
  haveI : Nonempty ι := by
    by_contra! he
    simp at ht
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by unfold d; exact_mod_cast (Fintype.card_pos (α := ι))
  have h := sum_le_sum (s := univ) fun i _ =>
    negMulLog_le_one_sub_self (mul_nonneg (hp i) hd.le)
  simp only [negMulLog_mul,sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,ht,
    sum_const,card_univ,nsmul_eq_mul,one_mul,mul_one] at h
  have e : negMulLog d = -d * log d := rfl
  rw [e] at h
  apply le_of_mul_le_mul_left _ hd
  change d * spectralSum p ≤ d * log d
  unfold spectralSum d at *
  linarith

theorem spectral_product {p : ι → ℝ} {q : κ → ℝ}
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) :
    spectralSum (fun x : ι × κ => p x.1 * q x.2) = spectralSum p + spectralSum q := by
  unfold spectralSum
  rw [Fintype.sum_prod_type]
  simp only [negMulLog_mul,sum_add_distrib,← sum_mul,← mul_sum,hp,hq,one_mul]

theorem spectral_continuous : Continuous (spectralSum (ι := ι)) :=
  continuous_finsetSum _ fun i _ => continuous_negMulLog.comp (continuous_apply i)

structure Density (ι : Type*) [Fintype ι] where
  matrix : Matrix ι ι ℂ
  positive : matrix.PosSemidef
  normalized : matrix.trace = 1

variable [DecidableEq ι]

def weights (ρ : Density ι) := ρ.positive.isHermitian.eigenvalues

def vonEntropy (ρ : Density ι) := spectralSum (weights ρ)

theorem weights_nonneg (ρ : Density ι) (i : ι) : 0 ≤ weights ρ i :=
  ρ.positive.eigenvalues_nonneg i

theorem weights_sum (ρ : Density ι) : ∑ i, weights ρ i = 1 := by
  have h := ρ.positive.isHermitian.trace_eq_sum_eigenvalues
  rw [ρ.normalized] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  exact h.symm

theorem vonEntropy_bounds (ρ : Density ι) :
    0 ≤ vonEntropy ρ ∧ vonEntropy ρ ≤ log (Fintype.card ι) :=
  ⟨spectral_nonneg (weights_nonneg ρ) (weights_sum ρ),
    spectral_upper (weights_nonneg ρ) (weights_sum ρ)⟩

theorem pure_entropy (ρ : Density ι) (h : ρ.matrix.rank = 1) : vonEntropy ρ = 0 := by
  classical
  have hc : Fintype.card {i // weights ρ i ≠ 0} = 1 :=
    ρ.positive.isHermitian.rank_eq_card_non_zero_eigs.symm.trans h
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hc
  have hz (j : ι) (hj : j ≠ i.val) : weights ρ j = 0 := by
    by_contra he
    exact hj (congrArg Subtype.val (hi ⟨j,he⟩))
  have ht := weights_sum ρ
  rw [sum_eq_single_of_mem i.val (mem_univ _) (fun j _ => hz j)] at ht
  apply sum_eq_zero
  intro j _
  by_cases e : j = i.val
  · rw [e,ht,negMulLog_one]
  · rw [hz j e,negMulLog_zero]

end
end Entropy
