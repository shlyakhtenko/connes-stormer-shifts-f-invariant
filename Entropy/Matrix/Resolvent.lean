import Entropy.Matrix.Diagonal

namespace Entropy
open Matrix
open scoped ComplexOrder Kronecker
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def energy (ρ σ : Density ι) (t : ℝ) (X Y : Matrix ι ι ℂ) : ℝ :=
  (Xᴴ * σ.matrix * Y).trace.re + t * (Y * ρ.matrix * Xᴴ).trace.re

def sourceTerm (ρ : Density ι) (X : Matrix ι ι ℂ) := (Xᴴ * ρ.matrix).trace.re

def trial (ρ σ : Density ι) (t : ℝ) (X : Matrix ι ι ℂ) :=
  2 * sourceTerm ρ X - energy ρ σ t X X

def Solves (ρ σ : Density ι) (t : ℝ) (Y : Matrix ι ι ℂ) : Prop :=
  σ.matrix * Y + (t : ℂ) • (Y * ρ.matrix) = ρ.matrix

theorem energy_nonneg (ρ σ : Density ι) {t : ℝ} (ht : 0 ≤ t) (X : Matrix ι ι ℂ) :
    0 ≤ energy ρ σ t X X :=
  add_nonneg (Complex.nonneg_iff.mp (σ.positive.conjTranspose_mul_mul_same X).trace_nonneg).1
    (mul_nonneg ht (Complex.nonneg_iff.mp (ρ.positive.mul_mul_conjTranspose_same X).trace_nonneg).1)

theorem energy_symm (ρ σ : Density ι) (t : ℝ) (X Y : Matrix ι ι ℂ) :
    energy ρ σ t X Y = energy ρ σ t Y X := by
  have he (M : Matrix ι ι ℂ) : M.trace.re = Mᴴ.trace.re := by simp
  unfold energy
  rw [he (Xᴴ * σ.matrix * Y),he (Y * ρ.matrix * Xᴴ)]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,ρ.positive.isHermitian.eq,
    σ.positive.isHermitian.eq,Matrix.mul_assoc]

theorem energy_sub (ρ σ : Density ι) (t : ℝ) (X Y : Matrix ι ι ℂ) :
    energy ρ σ t (X-Y) (X-Y) =
      energy ρ σ t X X - 2 * energy ρ σ t X Y + energy ρ σ t Y Y := by
  have h := energy_symm ρ σ t X Y
  unfold energy at *
  simp only [conjTranspose_sub,sub_mul,mul_sub,trace_sub,Complex.sub_re]
  linarith

theorem energy_solution {ρ σ : Density ι} {t : ℝ} {Y : Matrix ι ι ℂ} (h : Solves ρ σ t Y)
    (X : Matrix ι ι ℂ) : energy ρ σ t X Y = sourceTerm ρ X := by
  have he := congrArg (fun M => (Xᴴ * M).trace.re) h
  dsimp only at he
  rw [mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᴴ Y,← trace_mul_cycle Y ρ.matrix Xᴴ] at he
  exact he

theorem trial_max {ρ σ : Density ι} {t : ℝ} (ht : 0 ≤ t) {Y : Matrix ι ι ℂ}
    (h : Solves ρ σ t Y) (X : Matrix ι ι ℂ) : trial ρ σ t X ≤ sourceTerm ρ Y := by
  have hn := energy_nonneg ρ σ ht (X-Y)
  rw [energy_sub,energy_solution h,energy_solution h] at hn
  unfold trial
  linarith

variable [DecidableEq κ]

theorem trial_lift (ρ σ : Density (ι × κ)) (t : ℝ) (X : Matrix ι ι ℂ) :
    trial ρ σ t (X ⊗ₖ (1 : Matrix κ κ ℂ)) = trial (marginalA ρ) (marginalA σ) t X := by
  unfold trial sourceTerm energy
  rw [conjTranspose_kronecker,conjTranspose_one,trace_mul_comm _ ρ.matrix,trace_localA,
    trace_mul_comm (marginalA ρ).matrix]
  have h (M : Density (ι × κ)) (U V : Matrix ι ι ℂ) :
      ((U ⊗ₖ (1 : Matrix κ κ ℂ)) * M.matrix * (V ⊗ₖ (1 : Matrix κ κ ℂ))).trace =
      (U * (marginalA M).matrix * V).trace := by
    rw [trace_mul_cycle,← mul_kronecker_mul,Matrix.one_mul,trace_mul_comm,trace_localA,
      trace_mul_cycle U,trace_mul_comm (V * U)]
  rw [h,h]

theorem resolvent_partial_trace {ρ σ : Density (ι × κ)} {t : ℝ} (ht : 0 ≤ t)
    {Y : Matrix (ι × κ) (ι × κ) ℂ} {X : Matrix ι ι ℂ} (h : Solves ρ σ t Y)
    (hx : Solves (marginalA ρ) (marginalA σ) t X) :
    sourceTerm (marginalA ρ) X ≤ sourceTerm ρ Y := by
  have he := trial_max ht h (X ⊗ₖ (1 : Matrix κ κ ℂ))
  rw [trial_lift,trial,energy_solution hx] at he
  linarith

variable [DecidableEq ι]
open Unitary

def eigU (ρ : Density ι) := ρ.positive.isHermitian.eigenvectorUnitary

def eigD (ρ : Density ι) := diagonal (fun i => (weights ρ i : ℂ))

def relativeU (ρ σ : Density ι) := star (eigU σ) * eigU ρ

def quotientMatrix (ρ σ : Density ι) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (relativeU ρ σ).val i j *
    ((weights ρ j / (weights σ i + t * weights ρ j) : ℝ) : ℂ)

def optimizer (ρ σ : Density ι) (t : ℝ) : Matrix ι ι ℂ :=
  (eigU σ).val * quotientMatrix ρ σ t * star (eigU ρ).val

theorem eig_decomp (ρ : Density ι) :
    ρ.matrix = (eigU ρ).val * eigD ρ * star (eigU ρ).val :=
  ρ.positive.isHermitian.spectral_theorem

theorem quotient_solves (ρ σ : Density ι) {t : ℝ} (ht : 0 < t) :
    eigD σ * quotientMatrix ρ σ t + (t : ℂ) • (quotientMatrix ρ σ t * eigD ρ) =
      (relativeU ρ σ).val * eigD ρ := by
  ext i j
  simp only [eigD,add_apply,smul_apply,diagonal_mul,mul_diagonal,quotientMatrix,of_apply,
    smul_eq_mul]
  by_cases h : weights ρ j = 0
  · simp [h]
  have hp := lt_of_le_of_ne (weights_nonneg ρ j) (Ne.symm h)
  have hd := add_pos_of_nonneg_of_pos (weights_nonneg σ i) (mul_pos ht hp)
  have e := congrArg Complex.ofReal (div_mul_cancel₀ (weights ρ j) hd.ne')
  rw [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_mul] at e
  conv_rhs => rw [← e]
  ring

theorem optimizer_solves (ρ σ : Density ι) {t : ℝ} (ht : 0 < t) :
    Solves ρ σ t (optimizer ρ σ t) := by
  have h := congrArg (fun Z : Matrix ι ι ℂ => (eigU σ).val * Z * star (eigU ρ).val)
    (quotient_solves ρ σ ht)
  dsimp only at h
  rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul] at h
  unfold Solves optimizer
  rw [eig_decomp σ,eig_decomp ρ]
  have he : (relativeU ρ σ).val = star (eigU σ).val * (eigU ρ).val := rfl
  have cancel (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
      star U.val * (U.val * A) = A := by rw [← Matrix.mul_assoc,U.property.1,Matrix.one_mul]
  have cancel' (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
      U.val * (star U.val * A) = A := by rw [← Matrix.mul_assoc,U.property.2,Matrix.one_mul]
  rw [he] at h
  simp only [Matrix.mul_assoc,cancel,cancel'] at h ⊢
  exact h

def resolventValue (ρ σ : Density ι) (t : ℝ) := sourceTerm ρ (optimizer ρ σ t)

theorem resolvent_mono (ρ σ : Density (ι × κ)) {t : ℝ} (ht : 0 < t) :
    resolventValue (marginalA ρ) (marginalA σ) t ≤ resolventValue ρ σ t :=
  resolvent_partial_trace ht.le (optimizer_solves ρ σ ht) (optimizer_solves _ _ ht)

end
end Entropy
