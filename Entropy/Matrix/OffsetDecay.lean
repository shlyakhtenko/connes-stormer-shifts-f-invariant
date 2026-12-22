import Mathlib.Analysis.PSeries
import Entropy.Matrix.TomitaOffset

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S
local notation "C" => tomitaDifference S

theorem offset_step (x : H) : ‖D x‖ ≤ ‖x‖ :=
  ((D).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (offset_contraction S))

theorem offset_decay_sq (n : ℕ) (v : H) :
    ((n : ℝ) + 1) * ‖(D^n * F) v‖^2 + ‖(D^(n+1)) v‖^2 ≤ ‖v‖^2 := by
  induction n with
  | zero => simpa using (offset_norm_sq S v).le
  | succ n ih =>
    have h := offset_norm_sq S ((D^(n+1)) v)
    rw [← ContinuousLinearMap.mul_apply,((offset_commute S).pow_right _).eq,
      ← ContinuousLinearMap.mul_apply D,← pow_succ'] at h
    have hle : ‖(D^(n+1) * F) v‖^2 ≤ ‖(D^n * F) v‖^2 := by
      rw [pow_succ' D n,mul_assoc,ContinuousLinearMap.mul_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (offset_step S _) 2
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem offset_decay_norm (n : ℕ) : ‖D^n * F‖ ≤ Real.sqrt (1 / ((n:ℝ)+1)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),one_div,← div_eq_inv_mul,
    le_div_iff₀ (by positivity),mul_comm]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (offset_decay_sq S n v)

theorem offset_four_bound [Nontrivial H] (n : ℕ) :
    ‖D^n * F^4‖ ≤ 16 * (1 / ((n:ℝ)+1)^2) := by
  let k := n / 4
  have he : n - k*4 + k*4 = n := Nat.sub_add_cancel (by dsimp [k]; omega)
  have hf : D^n * F^4 = D^(n-k*4) * (D^k * F)^4 := by
    rw [((offset_commute S).symm.pow_left k).mul_pow,← pow_mul,← mul_assoc,← pow_add,he]
  rw [hf]
  have hd : ‖D^(n-k*4)‖ ≤ 1 :=
    (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (offset_contraction S))
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hd).trans
    ((norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) (offset_decay_norm S k) 4).trans ?_)))
  rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]
  have h : (n:ℝ)+1 ≤ 4*((k:ℝ)+1) := by exact_mod_cast (show n+1 ≤ 4*(k+1) by dsimp [k]; omega)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

theorem summable_offset [Nontrivial H] (x : H) :
    Summable (fun n : ℕ => ‖(D^n) ((F^4) x)‖) := by
  have hs : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((hs.mul_left 16).mul_right ‖x‖)
  intro n
  exact ((D^n * F^4).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (offset_four_bound S n) (norm_nonneg _))

theorem dense_offset_test : DenseRange (fun x : H => (F^4) x) := by
  have hd := absolute_dense S
  have hc := (F).continuous
  rw [show F^4 = F * (F * (F * F)) by rw [pow_succ' F 3,pow_succ' F 2,pow_two]]
  exact hd.comp (hd.comp (hd.comp hd hc) hc) hc

end
end Entropy
