import Entropy.Matrix.Product
import Mathlib.Analysis.Convex.Jensen

namespace Entropy
open Matrix Real Unitary Finset
open scoped ComplexConjugate ComplexOrder Kronecker
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem diagonal_jensen (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (w : ι → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = 1) (hc : ∀ j, ∑ i, w i j = 1) :
    spectralSum p ≤ spectralSum (fun i => ∑ j, w i j * p j) := by
  have h (i : ι) : ∑ j, w i j * negMulLog (p j) ≤ negMulLog (∑ j, w i j * p j) :=
    concaveOn_negMulLog.le_map_sum (fun j _ => hw i j) (hr i) (fun j _ => hp j)
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_comm] at hh
  simpa only [← sum_mul,hc,one_mul] using hh

variable [DecidableEq ι]

theorem unitary_row (u : unitary (Matrix ι ι ℂ)) (i : ι) :
    ∑ j, Complex.normSq (u.val i j) = 1 := by
  have h := congrArg (fun m : Matrix ι ι ℂ => m i i) u.property.2
  apply Complex.ofReal_injective
  simpa [star_eq_conjTranspose, Matrix.mul_apply, Complex.mul_conj] using h

theorem unitary_col (u : unitary (Matrix ι ι ℂ)) (j : ι) :
    ∑ i, Complex.normSq (u.val i j) = 1 := by
  simpa [star_eq_conjTranspose] using unitary_row (star u) j

theorem unitary_diagonal (u : unitary (Matrix ι ι ℂ)) (p : ι → ℝ) (i : ι) :
    (conjStarAlgAut ℂ _ u (diagonal (fun j => (p j : ℂ))) i i).re =
      ∑ j, Complex.normSq (u.val i j) * p j := by
  rw [conjStarAlgAut_apply,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,Complex.star_def,
    mul_right_comm,Complex.mul_conj]
  simp

theorem diagonal_entropy (ρ : Density ι) (v : unitary (Matrix ι ι ℂ)) :
    vonEntropy ρ ≤ spectralSum (fun i => (conjStarAlgAut ℂ _ v ρ.matrix i i).re) := by
  let u := v * ρ.positive.isHermitian.eigenvectorUnitary
  have he : conjStarAlgAut ℂ _ v ρ.matrix =
      conjStarAlgAut ℂ _ u (diagonal (fun j => (weights ρ j : ℂ))) := by
    conv_lhs => rw [ρ.positive.isHermitian.spectral_theorem,← conjStarAlgAut_mul_apply]
    rfl
  simp only [he,unitary_diagonal]
  exact diagonal_jensen _ (weights_nonneg ρ) (fun i j => Complex.normSq (u.val i j))
    (fun i j => Complex.normSq_nonneg _) (unitary_row u) (unitary_col u)

omit [DecidableEq ι] in
theorem scalar_entropy_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : x ≤ z) :
    negMulLog x ≤ y * z - x - x * log y - x * log z := by
  rcases hx.eq_or_lt with e | e
  · subst x
    simpa using mul_nonneg hy hz
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos (e.trans_le hy) (e.trans_le hz)) e)
  rw [Real.log_div (mul_pos (e.trans_le hy) (e.trans_le hz)).ne' e.ne',
    Real.log_mul (e.trans_le hy).ne' (e.trans_le hz).ne'] at h
  have ht := mul_le_mul_of_nonneg_left h e.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ e.ne'] at ht
  unfold negMulLog
  linarith

omit [DecidableEq ι] in
theorem classical_subadditive {p : ι → κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (ha : ∀ i, ∑ j, p i j = a i) (hb : ∀ j, ∑ i, p i j = b j)
    (ht : ∑ j, b j = 1) :
    spectralSum (fun x : ι × κ => p x.1 x.2) ≤ spectralSum a + spectralSum b := by
  have h (i : ι) : ∑ j, negMulLog (p i j) ≤ negMulLog (a i) - ∑ j, p i j * log (b j) := by
    have k := sum_le_sum (s := univ) fun j _ => scalar_entropy_bound (hp i j)
      ((single_le_sum (f := p i) (fun j _ => hp i j) (mem_univ j)).trans (ha i).le)
      ((single_le_sum (f := fun i => p i j) (fun i _ => hp i j)
        (mem_univ i)).trans (hb j).le)
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,ht,
      ← sum_mul,ha,mul_one,sub_self,zero_sub,← neg_mul] at k
    exact k
  unfold spectralSum
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum (s := univ) fun i _ => h i).trans
  rw [sum_sub_distrib,sum_comm (f := fun i j => p i j * log (b j))]
  simp only [← sum_mul,hb,negMulLog_eq_neg,sum_neg_distrib,sub_eq_add_neg,le_refl]

variable [DecidableEq κ]

def tensorUnitary (u : unitary (Matrix ι ι ℂ)) (v : unitary (Matrix κ κ ℂ)) :
    unitary (Matrix (ι × κ) (ι × κ) ℂ) :=
  ⟨u.val ⊗ₖ v.val, by
    have he : star (u.val ⊗ₖ v.val) = star u.val ⊗ₖ star v.val := conjTranspose_kronecker _ _
    constructor <;> rw [he,← mul_kronecker_mul] <;> simp⟩

omit [DecidableEq ι] in
theorem trace_localA (ρ : Density (ι × κ)) (a : Matrix ι ι ℂ) :
    (ρ.matrix * (a ⊗ₖ (1 : Matrix κ κ ℂ))).trace = ((marginalA ρ).matrix * a).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    if_true,marginalA_entry,Finset.sum_mul]
  exact sum_congr rfl (fun _ _ => sum_comm)

omit [DecidableEq κ] in
theorem trace_localB (ρ : Density (ι × κ)) (b : Matrix κ κ ℂ) :
    (ρ.matrix * ((1 : Matrix ι ι ℂ) ⊗ₖ b)).trace = ((marginalB ρ).matrix * b).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
    marginalB_entry,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp

def rotate (ρ : Density ι) (u : unitary (Matrix ι ι ℂ)) : Density ι where
  matrix := conjStarAlgAut ℂ _ u ρ.matrix
  positive := ρ.positive.mul_mul_conjTranspose_same _
  normalized := by
    rw [conjStarAlgAut_apply,trace_mul_cycle]
    simp [ρ.normalized]

theorem trace_rotate (ρ : Density ι) (u : unitary (Matrix ι ι ℂ)) (a : Matrix ι ι ℂ) :
    ((rotate ρ u).matrix * a).trace = (ρ.matrix * (star u.val * a * u.val)).trace := by
  change (u.val * ρ.matrix * star u.val * a).trace = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem rotate_marginalA (ρ : Density (ι × κ)) (u : unitary (Matrix ι ι ℂ))
    (v : unitary (Matrix κ κ ℂ)) :
    marginalA (rotate ρ (tensorUnitary u v)) = rotate (marginalA ρ) u := by
  apply density_ext
  ext i j
  have h := trace_localA (rotate ρ (tensorUnitary u v)) (Matrix.single j i 1)
  rw [trace_rotate] at h
  have he : star (u.val ⊗ₖ v.val) = star u.val ⊗ₖ star v.val := conjTranspose_kronecker _ _
  simp only [tensorUnitary,he,← mul_kronecker_mul,Matrix.mul_one,v.property.1,
    trace_localA,← trace_rotate,trace_mul_single] at h
  simpa using h.symm
theorem rotate_marginalB (ρ : Density (ι × κ)) (u : unitary (Matrix ι ι ℂ))
    (v : unitary (Matrix κ κ ℂ)) :
    marginalB (rotate ρ (tensorUnitary u v)) = rotate (marginalB ρ) v := by
  apply density_ext
  ext i j
  have h := trace_localB (rotate ρ (tensorUnitary u v)) (Matrix.single j i 1)
  rw [trace_rotate] at h
  have he : star (u.val ⊗ₖ v.val) = star u.val ⊗ₖ star v.val := conjTranspose_kronecker _ _
  simp only [tensorUnitary,he,← mul_kronecker_mul,Matrix.mul_one,u.property.1,
    trace_localB,← trace_rotate,trace_mul_single] at h
  simpa using h.symm
def eigenRotation (ρ : Density ι) := star ρ.positive.isHermitian.eigenvectorUnitary

theorem rotated_weight (ρ : Density ι) (i : ι) :
    ((rotate ρ (eigenRotation ρ)).matrix i i).re = weights ρ i := by
  unfold rotate eigenRotation
  simp only [IsHermitian.conjStarAlgAut_star_eigenvectorUnitary,diagonal_apply_eq,
    Function.comp_apply,weights]
  rfl

theorem entropy_subadditive (ρ : Density (ι × κ)) :
    vonEntropy ρ ≤ vonEntropy (marginalA ρ) + vonEntropy (marginalB ρ) := by
  let u := eigenRotation (marginalA ρ)
  let v := eigenRotation (marginalB ρ)
  let σ := rotate ρ (tensorUnitary u v)
  let p (i : ι) (j : κ) := (σ.matrix (i,j) (i,j)).re
  have hp (i : ι) (j : κ) : 0 ≤ p i j := (Complex.nonneg_iff.mp σ.positive.diag_nonneg).1
  have ha (i : ι) : ∑ j, p i j = weights (marginalA ρ) i := by
    unfold p
    rw [← Complex.re_sum,← marginalA_entry]
    unfold σ
    rw [rotate_marginalA]
    exact rotated_weight _ _
  have hb (j : κ) : ∑ i, p i j = weights (marginalB ρ) j := by
    unfold p
    rw [← Complex.re_sum,← marginalB_entry]
    unfold σ
    rw [rotate_marginalB]
    exact rotated_weight _ _
  exact (diagonal_entropy ρ (tensorUnitary u v)).trans
    (classical_subadditive hp ha hb (weights_sum _))

theorem mutualInfo_nonneg (ρ : Density (ι × κ)) : 0 ≤ mutualInfo ρ :=
  sub_nonneg.mpr (entropy_subadditive ρ)

end
end Entropy
