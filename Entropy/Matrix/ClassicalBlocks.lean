import Entropy.Matrix.BlockEntropy

namespace Entropy
open Matrix Finset Unitary
open scoped ComplexOrder
noncomputable section
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

def branchIndex : (Σ _ : K, I) ≃ I × K where
  toFun a := (a.2,a.1)
  invFun a := ⟨a.2,a.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem classical_spectrum (τ : Density (Σ _ : K, I)) (p : K → ℝ) (σ : K → Density I)
    (hb : τ.matrix = blockDiagonal' (fun a => (p a : ℂ) • (σ a).matrix)) :
    vonEntropy τ = spectralSum (fun i : Σ _ : K, I => p i.1 * weights (σ i.1) i.2) := by
  let q := fun a i => p a * weights (σ a) i
  let W := fun a => (σ a).positive.isHermitian.eigenvectorUnitary
  let U := fun a => (W a).val
  let V := fun a => star (U a)
  let D := fun a => diagonal (fun i => (q a i : ℂ))
  let B := fun a => (p a : ℂ) • (σ a).matrix
  change τ.matrix = blockDiagonal' B at hb
  have he : B = fun a => U a * D a * V a := by
    funext a
    have he' := (σ a).positive.isHermitian.spectral_theorem
    rw [conjStarAlgAut_apply] at he'
    have hd : D a = (p a : ℂ) • diagonal (fun i => (weights (σ a) i : ℂ)) := by
      ext i j
      by_cases e : i = j <;> simp [D,q,e]
    rw [hd,mul_smul_comm,smul_mul_assoc]
    exact congrArg (fun X => (p a : ℂ) • X) he'
  have hv : (fun a => V a * U a) = 1 := by
    funext a
    exact (W a).property.1
  have hc : τ.matrix.charpoly =
      (diagonal (fun i : Σ _ : K, I => (q i.1 i.2 : ℂ))).charpoly := by
    rw [hb,he,blockDiagonal'_mul,blockDiagonal'_mul,charpoly_mul_comm,
      ← Matrix.mul_assoc,← blockDiagonal'_mul,hv,blockDiagonal'_one,one_mul]
    simp only [D,blockDiagonal'_diagonal]
  exact entropy_of_charpoly τ (fun i => q i.1 i.2) hc

theorem classical_blocks (ρ : Density (I × K)) (p : K → ℝ) (σ : K → Density I)
    (h : ∀ i j a b, ρ.matrix (i,a) (j,b) =
      if a = b then (p a : ℂ) * (σ a).matrix i j else 0) :
    vonEntropy ρ = spectralSum p + ∑ a, p a * vonEntropy (σ a) := by
  let B := fun a => (p a : ℂ) • (σ a).matrix
  have hb : (relabel branchIndex ρ).matrix = blockDiagonal' B := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change ρ.matrix (i,a) (j,b) = _
    rw [h]
    by_cases he : a = b
    · subst b
      rw [if_pos rfl,blockDiagonal'_apply_eq]
      rfl
    rw [if_neg he,blockDiagonal'_apply_ne _ _ _ he]
  rw [← relabel_entropy branchIndex,classical_spectrum _ p σ hb]
  unfold spectralSum
  rw [Fintype.sum_sigma]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [Real.negMulLog_mul,sum_add_distrib,← sum_mul,← mul_sum,weights_sum,one_mul,
    vonEntropy,spectralSum]


end
end Entropy
