import Entropy.Matrix.Spectral
import Mathlib.Analysis.Matrix.Order

namespace Entropy
open Matrix Real Unitary
open scoped ComplexOrder Kronecker
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def productDensity (ρ : Density ι) (σ : Density κ) : Density (ι × κ) where
  matrix := ρ.matrix ⊗ₖ σ.matrix
  positive := ρ.positive.kronecker σ.positive
  normalized := by rw [trace_kronecker,ρ.normalized,σ.normalized,one_mul]

theorem entropy_of_charpoly (ρ : Density ι) (p : ι → ℝ)
    (he : ρ.matrix.charpoly = (diagonal (fun i => (p i : ℂ))).charpoly) :
    vonEntropy ρ = spectralSum p := by
  have h := ρ.positive.isHermitian.roots_charpoly_eq_eigenvalues
  rw [he,charpoly_diagonal,Polynomial.roots_prod] at h
  · simp at h
    have h' := congrArg (fun s : Multiset ℂ => (s.map (fun z => negMulLog z.re)).sum) h
    simp only [Multiset.map_map,Function.comp_def,Complex.ofReal_re] at h'
    exact h'.symm
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

theorem product_charpoly (ρ : Density ι) (σ : Density κ) :
    (productDensity ρ σ).matrix.charpoly =
      (diagonal (fun x : ι × κ => ((weights ρ x.1 * weights σ x.2 : ℝ) : ℂ))).charpoly := by
  change (ρ.matrix ⊗ₖ σ.matrix).charpoly = _
  conv_lhs =>
    rw [ρ.positive.isHermitian.spectral_theorem,σ.positive.isHermitian.spectral_theorem,
      conjStarAlgAut_apply,conjStarAlgAut_apply,mul_kronecker_mul,mul_kronecker_mul,
      charpoly_mul_comm,← mul_assoc,← mul_kronecker_mul]
  simp [diagonal_kronecker_diagonal,weights,Function.comp_def]

theorem entropy_product (ρ : Density ι) (σ : Density κ) :
    vonEntropy (productDensity ρ σ) = vonEntropy ρ + vonEntropy σ :=
  (entropy_of_charpoly _ _ (product_charpoly ρ σ)).trans
    (spectral_product (weights_sum ρ) (weights_sum σ))

def marginalA (ρ : Density (ι × κ)) : Density ι where
  matrix := ∑ j : κ, ρ.matrix.submatrix (fun i => (i,j)) (fun i => (i,j))
  positive := posSemidef_sum _ fun j _ => ρ.positive.submatrix _
  normalized := by
    rw [Matrix.trace_sum,← ρ.normalized,Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
    rfl

def marginalB (ρ : Density (ι × κ)) : Density κ where
  matrix := ∑ i : ι, ρ.matrix.submatrix (fun j => (i,j)) (fun j => (i,j))
  positive := posSemidef_sum _ fun i _ => ρ.positive.submatrix _
  normalized := by
    rw [Matrix.trace_sum,← ρ.normalized,Matrix.trace,Fintype.sum_prod_type]
    rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem marginalA_entry (ρ : Density (ι × κ)) (i k : ι) :
    (marginalA ρ).matrix i k = ∑ j, ρ.matrix (i,j) (k,j) := by
  simp [marginalA, Matrix.sum_apply]

omit [DecidableEq ι] [DecidableEq κ] in
theorem marginalB_entry (ρ : Density (ι × κ)) (j k : κ) :
    (marginalB ρ).matrix j k = ∑ i, ρ.matrix (i,j) (i,k) := by
  simp [marginalB, Matrix.sum_apply]

omit [DecidableEq ι] [DecidableEq κ] in
theorem density_ext {ρ σ : Density ι} (h : ρ.matrix = σ.matrix) : ρ = σ := by
  cases ρ; cases σ; congr

omit [DecidableEq ι] [DecidableEq κ] in
theorem product_marginalA (ρ : Density ι) (σ : Density κ) :
    marginalA (productDensity ρ σ) = ρ := by
  apply density_ext
  ext i k
  rw [marginalA_entry]
  change ∑ j, ρ.matrix i k * σ.matrix j j = _
  rw [← Finset.mul_sum]
  change ρ.matrix i k * σ.matrix.trace = _
  rw [σ.normalized,mul_one]

omit [DecidableEq ι] [DecidableEq κ] in
theorem product_marginalB (ρ : Density ι) (σ : Density κ) :
    marginalB (productDensity ρ σ) = σ := by
  apply density_ext
  ext j k
  rw [marginalB_entry]
  change ∑ i, ρ.matrix i i * σ.matrix j k = _
  rw [← Finset.sum_mul]
  change ρ.matrix.trace * σ.matrix j k = _
  rw [ρ.normalized,one_mul]

def mutualInfo (ρ : Density (ι × κ)) :=
  vonEntropy (marginalA ρ) + vonEntropy (marginalB ρ) - vonEntropy ρ

theorem mutualInfo_product (ρ : Density ι) (σ : Density κ) :
    mutualInfo (productDensity ρ σ) = 0 := by
  rw [mutualInfo,product_marginalA,product_marginalB,entropy_product,sub_self]

end
end Entropy
