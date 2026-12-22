import Entropy.Matrix.EntropySupport
namespace Entropy
open Matrix Finset Real Unitary
open scoped ComplexOrder
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] (d : α → Type)
  [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]

theorem scaled_block_entropy (ρ : Density (Σ a, d a)) (p : α → ℝ)
    (σ : ∀ a, Density (d a))
    (h : ρ.matrix = blockDiagonal' (fun a => (p a : ℂ) • (σ a).matrix)) :
    vonEntropy ρ = spectralSum p + ∑ a, p a * vonEntropy (σ a) := by
  let q := fun a i => p a * weights (σ a) i
  let W := fun a => (σ a).positive.isHermitian.eigenvectorUnitary
  let U := fun a => (W a).val
  let V := fun a => star (U a)
  let D := fun a => diagonal (fun i => (q a i : ℂ))
  have he : (fun a => (p a : ℂ) • (σ a).matrix) = fun a => U a * D a * V a := by
    funext a
    have he' := (σ a).positive.isHermitian.spectral_theorem
    rw [conjStarAlgAut_apply] at he'
    have hd : D a = (p a : ℂ) • diagonal (fun i => (weights (σ a) i : ℂ)) := by
      ext i j
      simp [D,q,diagonal_apply,mul_ite]
    rw [hd,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (fun z => (p a : ℂ) • z) he'
  have hv : (fun a => V a * U a) = 1 := by
    funext a
    exact (W a).property.1
  have hc : ρ.matrix.charpoly =
      (diagonal (fun i : Σ a, d a => (q i.1 i.2 : ℂ))).charpoly := by
    rw [h,he,blockDiagonal'_mul,blockDiagonal'_mul,charpoly_mul_comm,
      ← Matrix.mul_assoc,← blockDiagonal'_mul,hv,blockDiagonal'_one,one_mul]
    simp only [D,blockDiagonal'_diagonal]
  rw [entropy_of_charpoly ρ (fun i => q i.1 i.2) hc]
  unfold spectralSum
  rw [Fintype.sum_sigma]

  simp only [q,negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,weights_sum,one_mul,vonEntropy,spectralSum]
theorem embedded_block_entropy {I : Type} [Fintype I] [DecidableEq I]
    (ρ : Density I) (e : (Σ a, d a) ↪ I) (p : α → ℝ) (σ : ∀ a, Density (d a))
    (hz : ∀ i j, j ∉ Set.range e → ρ.matrix i j = 0)
    (hoff : ∀ a b, a ≠ b → ∀ i j, ρ.matrix (e ⟨a,i⟩) (e ⟨b,j⟩) = 0)
    (hon : ∀ a i j, ρ.matrix (e ⟨a,i⟩) (e ⟨a,j⟩) = (p a : ℂ) * (σ a).matrix i j) :
    vonEntropy ρ = spectralSum p + ∑ a, p a * vonEntropy (σ a) := by
  obtain ⟨τ,hτ,ht⟩ := entropy_support ρ e hz
  rw [ht]
  apply scaled_block_entropy d τ p σ
  rw [hτ]
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b
  · subst b
    rw [blockDiagonal'_apply_eq]
    exact hon a i j
  rw [blockDiagonal'_apply_ne _ _ _ h]
  exact hoff a b h i j
end
end Entropy
