import Entropy.Matrix.LogPath

namespace Entropy
open Matrix Real Finset Unitary
open scoped ComplexOrder Kronecker
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def testAverage (ρ : Density ι) (u : unitary (Matrix ι ι ℂ)) (p : ι → ℝ) (f : ℝ → ℝ) :=
  ∑ i, ((rotate ρ u).matrix i i).re * f (p i)

def diagFun (p : ι → ℝ) (f : ℝ → ℝ) := diagonal (fun i => (f (p i) : ℂ))

theorem avg_trace (ρ : Density ι) (u : unitary (Matrix ι ι ℂ)) (p : ι → ℝ) (f : ℝ → ℝ) :
    testAverage ρ u p f =
      (ρ.matrix * (star u.val * diagFun p f * u.val)).trace.re := by
  rw [← trace_rotate]
  simp [testAverage,diagFun,Matrix.trace,Matrix.mul_diagonal,Complex.mul_re]

theorem diagonal_fun_commute {p q : ι → ℝ} (W : Matrix ι ι ℂ)
    (h : diagFun p id * W = W * diagFun q id) (f : ℝ → ℝ) :
    diagFun p f * W = W * diagFun q f := by
  ext i j
  have he := congrArg (fun A : Matrix ι ι ℂ => A i j) h
  simp only [diagFun,diagonal_mul,mul_diagonal,id_eq] at he ⊢
  by_cases hz : W i j = 0
  · simp [hz]
  rw [mul_comm (W i j)] at he
  have e := Complex.ofReal_injective (mul_right_cancel₀ hz he)
  rw [e,mul_comm]

theorem avg_change (ρ σ : Density ι) (u : unitary (Matrix ι ι ℂ)) (p : ι → ℝ)
    (h : (rotate σ u).matrix = diagFun p id) (f : ℝ → ℝ) :
    testAverage ρ (eigenRotation σ) (weights σ) f = testAverage ρ u p f := by
  let v := eigenRotation σ
  have hv : (rotate σ v).matrix = diagFun (weights σ) id :=
    σ.positive.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have he : diagFun (weights σ) id * (v.val * star u.val) =
      v.val * star u.val * diagFun p id := by
    rw [← hv,← h]
    change v.val * σ.matrix * star v.val * (v.val * star u.val) =
      v.val * star u.val * (u.val * σ.matrix * star u.val)
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (star v.val) v.val,v.property.1,
      Matrix.mul_one,← Matrix.mul_assoc _ _ (star u.val),← Matrix.mul_assoc _ u.val,
      Matrix.mul_assoc _ (star u.val) u.val,u.property.1,Matrix.mul_one]
  have hc := diagonal_fun_commute _ he f
  have e := congrArg (fun X => star v.val * X * u.val) hc
  dsimp only at e
  simp only [← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc _ (star u.val) u.val,u.property.1,Matrix.mul_one,
    v.property.1,Matrix.one_mul] at e
  rw [avg_trace,avg_trace,e]

theorem avg_expand (ρ σ : Density ι) (f : ℝ → ℝ) :
    testAverage ρ (eigenRotation σ) (weights σ) f =
      ∑ j, ∑ i, overlap ρ σ i j * weights ρ j * f (weights σ i) := by
  have h : (rotate ρ (eigenRotation σ)).matrix =
      conjStarAlgAut ℂ _ (relativeU ρ σ) (diagonal (fun i => (weights ρ i : ℂ))) := by
    simp only [rotate]
    conv_lhs => rw [ρ.positive.isHermitian.spectral_theorem,← conjStarAlgAut_mul_apply]
    rfl
  unfold testAverage
  simp only [h,unitary_diagonal,Finset.sum_mul,overlap]
  rw [sum_comm]

theorem support_of_avg (ρ σ : Density ι) (u : unitary (Matrix ι ι ℂ)) (p : ι → ℝ)
    (h : (rotate σ u).matrix = diagFun p id)
    (hs : ∀ i, p i = 0 → ((rotate ρ u).matrix i i).re = 0) : Supported ρ σ := by
  let f (x : ℝ) : ℝ := if x = 0 then 1 else 0
  have he := avg_change ρ σ u p h f
  have hz : testAverage ρ u p f = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases e : p i = 0
    · rw [hs i e,zero_mul]
    · simp [f,e]
  rw [avg_expand,hz] at he
  have hp (j i : ι) : 0 ≤ overlap ρ σ i j * weights ρ j * f (weights σ i) :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (weights_nonneg ρ j))
      (by unfold f; split <;> simp)
  intro i j hij
  have h₁ := (sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg fun l _ => hp k l)).mp he
  have h₂ := (sum_eq_zero_iff_of_nonneg (fun k _ => hp j k)).mp (h₁ j (mem_univ _))
  simpa [f,hij] using h₂ i (mem_univ _)

variable [Fintype κ] [DecidableEq κ]

def reference (ρ : Density (ι × κ)) := productDensity (marginalA ρ) (marginalB ρ)

def productRotation (ρ : Density (ι × κ)) :=
  tensorUnitary (eigenRotation (marginalA ρ)) (eigenRotation (marginalB ρ))

def prodWeights (ρ : Density (ι × κ)) (x : ι × κ) :=
  weights (marginalA ρ) x.1 * weights (marginalB ρ) x.2

theorem conjugate_eig (τ : Density ι) :
    (eigenRotation τ).val * τ.matrix * star (eigenRotation τ).val = eigD τ :=
  τ.positive.isHermitian.conjStarAlgAut_star_eigenvectorUnitary

theorem reference_diagonal (ρ : Density (ι × κ)) :
    (rotate (reference ρ) (productRotation ρ)).matrix = diagFun (prodWeights ρ) id := by
  let u := eigenRotation (marginalA ρ)
  let v := eigenRotation (marginalB ρ)
  have he : star (u.val ⊗ₖ v.val) = star u.val ⊗ₖ star v.val := conjTranspose_kronecker _ _
  change (u.val ⊗ₖ v.val) * ((marginalA ρ).matrix ⊗ₖ (marginalB ρ).matrix) *
    star (u.val ⊗ₖ v.val) = _
  rw [he,← mul_kronecker_mul,← mul_kronecker_mul]
  unfold u v
  rw [conjugate_eig,conjugate_eig]
  simp [eigD,diagonal_kronecker_diagonal,diagFun,prodWeights]

def jointProb (ρ : Density (ι × κ)) (i : ι) (j : κ) :=
  ((rotate ρ (productRotation ρ)).matrix (i,j) (i,j)).re

theorem joint_rows (ρ : Density (ι × κ)) (i : ι) :
    ∑ j, jointProb ρ i j = weights (marginalA ρ) i := by
  unfold jointProb productRotation
  rw [← Complex.re_sum,← marginalA_entry,rotate_marginalA,rotated_weight]

theorem joint_cols (ρ : Density (ι × κ)) (j : κ) :
    ∑ i, jointProb ρ i j = weights (marginalB ρ) j := by
  unfold jointProb productRotation
  rw [← Complex.re_sum,← marginalB_entry,rotate_marginalB,rotated_weight]

theorem joint_vanish (ρ : Density (ι × κ)) (i : ι) (j : κ) (h : prodWeights ρ (i,j) = 0) :
    jointProb ρ i j = 0 := by
  have hp (k : ι) (l : κ) : 0 ≤ jointProb ρ k l :=
    (Complex.nonneg_iff.mp (rotate ρ (productRotation ρ)).positive.diag_nonneg).1
  rcases mul_eq_zero.mp h with h | h
  · exact (sum_eq_zero_iff_of_nonneg (fun k _ => hp i k)).mp
      ((joint_rows ρ i).trans h) j (mem_univ _)
  · exact (sum_eq_zero_iff_of_nonneg (fun k _ => hp k j)).mp
      ((joint_cols ρ j).trans h) i (mem_univ _)

theorem reference_supported (ρ : Density (ι × κ)) : Supported ρ (reference ρ) :=
  support_of_avg ρ _ _ _ (reference_diagonal ρ) (fun x => joint_vanish ρ x.1 x.2)
theorem reference_log (ρ : Density (ι × κ)) :
    testAverage ρ (productRotation ρ) (prodWeights ρ) log =
      -vonEntropy (marginalA ρ) - vonEntropy (marginalB ρ) := by
  have he (i : ι) (j : κ) :
      jointProb ρ i j * log (prodWeights ρ (i,j)) =
      jointProb ρ i j * log (weights (marginalA ρ) i) +
      jointProb ρ i j * log (weights (marginalB ρ) j) := by
    by_cases hz : prodWeights ρ (i,j) = 0
    · rw [joint_vanish ρ i j hz]; ring
    change weights (marginalA ρ) i * weights (marginalB ρ) j ≠ 0 at hz
    rw [prodWeights,log_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),mul_add]
  unfold testAverage
  rw [Fintype.sum_prod_type]
  change ∑ i, ∑ j, jointProb ρ i j * log (prodWeights ρ (i,j)) = _
  simp only [he,sum_add_distrib,← sum_mul,joint_rows]
  rw [sum_comm (f := fun i j => jointProb ρ i j * log (weights (marginalB ρ) j))]
  simp only [← sum_mul,joint_cols,vonEntropy,spectralSum,negMulLog_eq_neg,sum_neg_distrib]
  ring

theorem relative_reference (ρ : Density (ι × κ)) :
    relEntropy ρ (reference ρ) = mutualInfo ρ := by
  have h := avg_change ρ _ _ _ (reference_diagonal ρ) log
  rw [avg_expand,reference_log] at h
  simp only [relEntropy,logPath,zero_mul,add_zero,h,mutualInfo]
  ring

end
end Entropy
