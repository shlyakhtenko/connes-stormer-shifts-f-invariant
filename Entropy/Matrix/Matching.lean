import Entropy.Matrix.Bounds
import Entropy.Matrix.BlockEntropy

namespace Entropy
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  (r : I → K) (a : I → ℂ)

def matchColumns : Matrix (I × I) K ℂ :=
  Matrix.of fun x k => if x.1 = x.2 ∧ r x.1 = k then a x.1 else 0

def blockWeights (k : K) := ∑ i, if r i = k then Complex.normSq (a i) else 0

omit [Fintype K] in
theorem match_spectrum :
    (matchColumns r a)ᴴ * matchColumns r a =
      diagonal (fun k => (blockWeights r a k : ℂ)) := by
  ext j k
  rw [Matrix.mul_apply,Fintype.sum_prod_type,diagonal_apply]
  by_cases h : j = k
  · subst k
    rw [if_pos rfl,blockWeights,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · by_cases he : r i = j
      · simp [matchColumns,he,mul_comm,Complex.mul_conj]
      · simp [matchColumns,he]
    · intro l _ hl
      simp [matchColumns,Ne.symm hl]
    · simp
  · rw [if_neg h]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro l _
    by_cases he : r i = j
    · simp [matchColumns,he,h]
    · simp [matchColumns,he]

omit [Fintype I] in
theorem match_entry (i j k l : I) :
    (matchColumns r a * (matchColumns r a)ᴴ) (i,j) (k,l) =
      if i = j ∧ k = l ∧ r i = r k then a i * conj (a k) else 0 := by
  rw [Matrix.mul_apply,sum_eq_single (r i)]
  · by_cases hi : i = j
    · by_cases hk : k = l
      · by_cases hr : r i = r k
        · simp [matchColumns,← hi,← hk,hr]
        · simp [matchColumns,← hi,← hk,hr,Ne.symm hr]
      · simp [matchColumns,hk]
    · simp [matchColumns,hi]
  · intro b _ hb
    simp [matchColumns,Ne.symm hb]
  · simp

theorem match_entropy (ρ : Density (I × I))
    (h : ρ.matrix = matchColumns r a * (matchColumns r a)ᴴ) :
    vonEntropy ρ = spectralSum (blockWeights r a) := by
  let W := matchColumns r a
  let σ : Density K := ⟨Wᴴ * W,posSemidef_conjTranspose_mul_self W,by
    rw [trace_mul_comm,← h,ρ.normalized]⟩
  exact (entropy_swap_factors ρ σ W Wᴴ h rfl).trans
    (entropy_of_charpoly σ _ (congrArg charpoly (match_spectrum r a)))

theorem match_marginal (ρ : Density (I × I))
    (h : ρ.matrix = matchColumns r a * (matchColumns r a)ᴴ) :
    (marginalA ρ).matrix = diagonal (fun i => (Complex.normSq (a i) : ℂ)) := by
  ext i k
  rw [marginalA_entry,diagonal_apply,sum_eq_single i]
  · rw [h,match_entry]
    by_cases he : i = k
    · subst k
      simp [Complex.mul_conj]
    · simp [he,Ne.symm he]
  · intro j _ hj
    rw [h,match_entry,if_neg (fun h => hj h.1.symm)]
  · simp

end
end Entropy
