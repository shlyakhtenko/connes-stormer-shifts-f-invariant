import Entropy.Matrix.BlockEntropy
import Entropy.Matrix.Bounds
namespace Entropy
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem entropy_support (ρ : Density I) (e : J ↪ I)
    (hz : ∀ i j, j ∉ Set.range e → ρ.matrix i j = 0) :
    ∃ σ : Density J, σ.matrix = ρ.matrix.submatrix e e ∧ vonEntropy ρ = vonEntropy σ := by
  let A := ρ.matrix.submatrix id e
  let B := (1 : Matrix I I ℂ).submatrix e id
  have ha : ρ.matrix = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj
      rw [sum_eq_single k]
      · change ρ.matrix i (e k) = ρ.matrix i (e k) * (1 : Matrix I I ℂ) (e k) (e k)
        rw [Matrix.one_apply_eq,mul_one]
      · intro x _ hx
        simp [B,e.injective.ne hx]
      simp
    rw [hz i j hj]
    symm
    apply sum_eq_zero
    intro k _
    simp [B,show e k ≠ j from fun h => hj ⟨k,h⟩]
  have hb : ρ.matrix.submatrix e e = B * A := by
    ext i j
    simp [A,B,Matrix.mul_apply,Matrix.one_apply]
  have ht : (ρ.matrix.submatrix e e).trace = 1 := by
    rw [hb,trace_mul_comm,← ha,ρ.normalized]
  let σ : Density J := ⟨_,ρ.positive.submatrix e,ht⟩
  exact ⟨σ,rfl,entropy_swap_factors ρ σ A B ha hb⟩
end
end Entropy
