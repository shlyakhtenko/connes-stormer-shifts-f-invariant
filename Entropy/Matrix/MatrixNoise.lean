import Entropy.Matrix.AmplifiedFactor
import Entropy.Matrix.MixedVector
import Entropy.Matrix.SupportAnnihilator

namespace Entropy
open Matrix VonNeumannAlgebra WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 750000
variable {H I κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype κ] (v : H) (w : κ → H) (r : ℝ)
local notation "E" => PiLp 2 (fun _ : Option κ => H)

omit [CompleteSpace H] [Fintype κ] in
theorem mixed_zero (hr : r ∈ Set.Ioo (0:ℝ) 1) (x : H →L[ℂ] H) :
    amplify x (mixedVector v w r) = 0 ↔ x v = 0 ∧ ∀ k, x (w k) = 0 := by
  have ha : (Real.sqrt (1-r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)).ne'
  have hb : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr.1).ne'
  constructor
  · intro hh
    constructor
    · have he := congrArg (fun y : E => y none) hh
      change x ((Real.sqrt (1-r) : ℂ) • v) = 0 at he
      rwa [map_smul,smul_eq_zero,or_iff_right ha] at he
    intro k
    have he := congrArg (fun y : E => y (some k)) hh
    change x ((Real.sqrt r : ℂ) • w k) = 0 at he
    rwa [map_smul,smul_eq_zero,or_iff_right hb] at he
  rintro ⟨hv,hw⟩
  ext k
  cases k <;> simp [amplify_apply,mixedVector,hv,hw]

variable [Fintype I] [DecidableEq I] [Nonempty I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

def matrixNoise (k : I × I) : H :=
  ((Real.sqrt (Fintype.card I) : ℂ)⁻¹) • siteUnit f k.1 k.2 v

theorem matrix_noise_norm (hv : ‖v‖ = 1) :
    ∑ k, ‖matrixNoise v f k‖^2 = 1 := by
  have he := trace_energy_one f v
  simp only [traceEnergy,ContinuousLinearMap.one_apply,hv,one_pow,div_eq_inv_mul] at he
  simpa only [matrixNoise,Fintype.sum_prod_type,norm_smul,norm_inv,mul_pow,inv_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (Nat.cast_nonneg _),
    ← Finset.mul_sum] using he

theorem matrix_noise_annihilator (hr : r ∈ Set.Ioo (0:ℝ) 1) (x : H →L[ℂ] H)
    (hx : amplify x (mixedVector v (matrixNoise v f) r) = 0) (a : Matrix I I ℂ) :
    amplify x (amplify (f a) (mixedVector v (matrixNoise v f) r)) = 0 := by
  have hd : (Real.sqrt (Fintype.card I) : ℂ)⁻¹ ≠ 0 := by
    have : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr this).ne')
  have h (i j : I) : x (siteUnit f i j v) = 0 := by
    have he := ((mixed_zero v _ r hr x).mp hx).2 (i,j)
    unfold matrixNoise at he
    rwa [map_smul,smul_eq_zero,or_iff_right hd] at he
  change amplify (x * f a) (mixedVector v (matrixNoise v f) r) = 0
  rw [mixed_zero v _ r hr]
  suffices hh : ∀ b : Matrix I I ℂ, x (f b v) = 0 by
    refine ⟨hh a,fun k => ?_⟩
    unfold matrixNoise siteUnit
    rw [map_smul,ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (f a),
      ← map_mul,hh,smul_zero]
  intro b
  induction b using Matrix.induction_on' with
  | h_zero => simp
  | h_add b c hb hc => simp [map_add,hb,hc]
  | h_std_basis i j t =>
    have he : single i j t = t • single i j (1 : ℂ) := by rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,ContinuousLinearMap.smul_apply,map_smul]
    exact (congrArg (t • ·) (h i j)).trans (smul_zero _)
end
end Entropy
