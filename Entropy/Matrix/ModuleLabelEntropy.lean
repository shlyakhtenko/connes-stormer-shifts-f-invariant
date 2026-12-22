import Entropy.Tree.ConditionalLimit
import Entropy.Matrix.RegularTrace
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
namespace Entropy
open Filter Topology Real Finset
noncomputable section
set_option maxHeartbeats 800000

theorem module_label_bounds {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    (log t + 1)*x - t*(x*x) ≤ negMulLog x ∧
    negMulLog x ≤ t⁻¹ + (log t - 1)*x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [ht.le]
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (mul_pos ht h)) h.le
  rw [log_mul ht.ne' h.ne'] at hl
  have hu := negMulLog_le_one_sub_self (mul_pos ht h).le
  rw [negMulLog,log_mul ht.ne' h.ne'] at hu
  unfold negMulLog
  constructor
  · linarith
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_inv_cancel₀ ht.ne']
  linarith

variable {N : AlgebraData} (T : N →ₗ[ℝ] ℝ) (hm : Monotone T) {t : ℝ}
include hm in
theorem module_label_trace (ht : 0 < t) (h1 : T 1 = t)
    (a : N) (ha : 0 ≤ a) (he : T a = 1) :
    log t + 1 - t * T (a*a) ≤ T (cfc negMulLog a) ∧ T (cfc negMulLog a) ≤ log t := by
  have hs : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha
  have h₁ : cfc (fun x : ℝ => (log t + 1)*x - t*(x*x)) a ≤ cfc negMulLog a :=
    cfc_mono (fun x hx => (module_label_bounds ht (spectrum_nonneg_of_nonneg ha hx)).1)
      (by fun_prop) continuous_negMulLog.continuousOn
  have h₂ : cfc negMulLog a ≤ cfc (fun x : ℝ => t⁻¹ + (log t - 1)*x) a :=
    cfc_mono (fun x hx => (module_label_bounds ht (spectrum_nonneg_of_nonneg ha hx)).2)
      continuous_negMulLog.continuousOn (by fun_prop)
  rw [cfc_sub (fun x : ℝ => (log t + 1)*x) (fun x => t*(x*x)) a,
    cfc_const_mul_id _ a hs,cfc_const_mul t (fun x => x*x),
    cfc_mul (fun x : ℝ => x) (fun x => x) a] at h₁
  rw [show cfc (fun x : ℝ => x) a = a from cfc_id ℝ a hs] at h₁
  rw [cfc_add a (fun _ : ℝ => t⁻¹) (fun x => (log t - 1)*x),
    cfc_const _ a hs,Algebra.algebraMap_eq_smul_one,cfc_const_mul_id _ a hs] at h₂
  constructor
  · simpa [map_smul,he] using hm h₁
  have h := hm h₂
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h1,he,inv_mul_cancel₀ ht.ne'] at h
  linarith

include hm in
theorem module_label_limit {D : Type} [Preorder D] (ht : 0 < t) (h1 : T 1 = t)
    (a : D → N) (ha : ∀ i, 0 ≤ a i) (he : ∀ i, T (a i) = 1)
    (hl : Tendsto (fun i => T (a i*a i)) atTop (𝓝 t⁻¹)) :
    Tendsto (fun i => T (cfc negMulLog (a i))) atTop (𝓝 (log t)) := by
  have hh := (hl.const_mul t).const_sub (log t + 1)
  rw [mul_inv_cancel₀ ht.ne',add_sub_cancel_right] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
    (fun i => (module_label_trace T hm ht h1 _ (ha i) (he i)).1)
    (fun i => (module_label_trace T hm ht h1 _ (ha i) (he i)).2)

theorem module_label_rate {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : Finset (FreeGroup ι) → ℝ} (hd : Submodular d)
    (hi : ∀ g A, d (leftSet g A) = d A) {l : ℝ} (hl : Tendsto d atTop (𝓝 l)) :
    f d = (((1 - (Fintype.card ι : ℝ)) * l : ℝ) : EReal) := by
  have h := ((hl.comp balls_top).const_mul (1 - 2*(Fintype.card ι : ℝ))).add
    (tendsto_finsetSum univ fun i _ => hl.comp (expanded_top i))
  rw [sum_const,card_univ,nsmul_eq_mul,show (1 - 2*(Fintype.card ι : ℝ))*l +
    Fintype.card ι*l = (1-(Fintype.card ι : ℝ))*l by ring] at h
  exact tendsto_nhds_unique (ball_limit hd (fun i => hi (FreeGroup.of i)))
    (EReal.tendsto_coe.mpr h)
end
end Entropy
