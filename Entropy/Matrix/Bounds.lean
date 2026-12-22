import Entropy.Matrix.TestLimit
import Entropy.Matrix.Diagonal

namespace Entropy
open Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem entropy_padded (ρ : Density ι) (n : ℕ) :
    (((Polynomial.X ^ n * ρ.matrix.charpoly).roots).map
      (fun z : ℂ => negMulLog z.re)).sum = vonEntropy ρ := by
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)
    (charpoly_monic _).ne_zero),Polynomial.roots_X_pow,
    ρ.positive.isHermitian.roots_charpoly_eq_eigenvalues]
  simp [vonEntropy,spectralSum,weights]
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul,ih]

theorem entropy_swap_factors (ρ : Density ι) (σ : Density κ)
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ)
    (ha : ρ.matrix = A * B) (hb : σ.matrix = B * A) :
    vonEntropy ρ = vonEntropy σ := by
  rw [← entropy_padded ρ (Fintype.card κ),← entropy_padded σ (Fintype.card ι),
    ha,hb,charpoly_mul_comm']

theorem conditional_bounds (ρ : Density (ι × κ)) :
    -vonEntropy (marginalA ρ) ≤ conditionalEntropy ρ ∧
      conditionalEntropy ρ ≤ vonEntropy (marginalA ρ) := by
  unfold conditionalEntropy
  refine ⟨?_,by linarith [entropy_subadditive ρ]⟩
  obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ρ.positive.nonneg
  let A := Zᴴ
  have ha : ρ.matrix = A * Aᴴ := by rw [show A = Zᴴ from rfl,conjTranspose_conjTranspose]; exact hZ
  let B : Matrix κ (ι × (ι × κ)) ℂ := Matrix.of fun j t => A (t.1,j) t.2
  have hb : (marginalB ρ).matrix = B * Bᴴ := by
    ext j k
    simp only [marginalB_entry,ha,Matrix.mul_apply,conjTranspose_apply,
      Fintype.sum_prod_type,B,of_apply]
  let σ : Density (ι × (ι × κ)) :=
    ⟨Bᴴ * B,posSemidef_conjTranspose_mul_self B,by
      rw [trace_mul_comm,← hb,(marginalB ρ).normalized]⟩
  have hs : σ.matrix = Bᴴ * B := rfl
  have h₁ : (marginalA σ).matrix = (marginalA ρ).matrixᵀ := by
    ext i k
    simp only [transpose_apply,marginalA_entry,hs,ha,Matrix.mul_apply,conjTranspose_apply,B,of_apply]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h₂ : (marginalB σ).matrix = Aᴴ * A := by
    ext i j
    simp only [marginalB_entry,hs,Matrix.mul_apply,conjTranspose_apply,B,of_apply,Fintype.sum_prod_type]
  have he : vonEntropy (marginalA σ) = vonEntropy (marginalA ρ) := by
    rw [← entropy_padded (marginalA σ) 0,← entropy_padded (marginalA ρ) 0,
      h₁,charpoly_transpose]
  have h := entropy_subadditive σ
  rw [he,← entropy_swap_factors ρ _ A Aᴴ ha h₂,
    ← entropy_swap_factors (marginalB ρ) σ B Bᴴ hb hs] at h
  linarith

open Filter Topology

theorem fixed_marginal_limit {D : Type*} [Preorder D] [Nonempty D]
    {F : D → ℝ} {S : Set ℝ} (τ : Density ι) (ha : Antitone F)
    (hs : ∀ d, F d ∈ S)
    (ht : ∀ x ∈ S, ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ)
      (ρ : Density (ι × γ)), marginalA ρ = τ ∧
      conditionalEntropy ρ = x ∧ ApproximatedTest F ρ) :
    Tendsto F atTop (𝓝 (sInf S)) := by
  refine limit_of_tests ha ⟨-vonEntropy τ,?_⟩ hs ?_
  · intro x hx
    obtain ⟨γ,fg,dg,ρ,hρ,rfl,_⟩ := ht x hx
    rw [← hρ]
    exact (conditional_bounds ρ).1
  · intro x hx
    obtain ⟨γ,fg,dg,ρ,_,hp⟩ := ht x hx
    exact ⟨ι,_,_,γ,fg,dg,ρ,hp⟩

end
end Entropy
