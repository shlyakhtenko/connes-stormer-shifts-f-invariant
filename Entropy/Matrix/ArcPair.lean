import Entropy.Matrix.ArcStrong

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S



variable (X : H →L[ℂ] H) (v w : H)
def arcVector (n : ℕ) : H := X (F ((D^n) ((F^4) v)))
def arcPair (n : ℕ) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ w).comp (ContinuousLinearMap.apply ℂ H (arcVector S X v n))

theorem arcPair_eq (n : ℕ) {t : ℝ} (ht : |t| < 1) :
    arcPair S X v w n (cfc (arcKernel n t) D) =
      (arcF t)⁻¹ • ⟪w,diskTerm S (F * X * F) ((F^4) v) n (t:ℂ)⟫_ℂ := by
  rw [arcKernelCFC S n ht]
  change ⟪w, (arcF t)⁻¹ • diskTerm S (F * X * F) ((F^4) v) n (t:ℂ)⟫_ℂ = _
  simp only [← Complex.coe_smul, inner_smul_right, smul_eq_mul]

theorem arcVector_sum : Summable (fun n => ‖arcVector S X v n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ ((summable_offset S v).mul_left ‖X * F‖)
  intro n
  exact (X * F).le_opNorm _

theorem arcPair_sum {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n => arcPair S X v w n (cfc (arcKernel n t) D))
      ((arcF t)⁻¹ • ⟪w,diskSeries S (F * X * F) v (t:ℂ)⟫_ℂ) := by
  have hz : ‖(t:ℂ)‖ < 1 := by simpa using ht
  have h : Summable (fun n => diskTerm S (F * X * F) ((F^4) v) n (t:ℂ)) :=
    Summable.of_norm_bounded ((summable_offset S v).mul_left
      (‖diskInv S (t:ℂ)‖ * ‖F * X * F‖)) fun n => disk_term_bound S _ _ _ hz
  exact (((innerSL ℂ w).hasSum h.hasSum).const_smul (arcF t)⁻¹).congr_fun
    (fun n => arcPair_eq S X v w n ht)

omit [Nontrivial H] in
theorem arcPairBound (n : ℕ) (A : H →L[ℂ] H) {B : ℝ} (hB : ‖A‖ ≤ B) :
    ‖arcPair S X v w n A‖ ≤ ‖w‖ * (B * ‖arcVector S X v n‖) :=
  (norm_inner_le_norm w (A (arcVector S X v n))).trans
    (mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _))

theorem arcTruncBound {s : ℝ} (hs' : s < 1) :
    ∃ B : ℝ, ∀ t ∈ Icc (-s) s, ∀ n, ‖cfc (arcKernel n t) D‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (spectrum.isCompact (𝕜 := ℝ) D)).exists_bound_of_continuousOn
    (arcKernelCont S 0 hs')
  refine ⟨max 0 B, fun t ht n => norm_cfc_le (le_max_left _ _) ?_⟩
  intro d hd
  have ht' := (abs_le.mpr ht).trans_lt hs'
  have hd' := arcSpec S hd
  have hp := arcDen_pos hd' ht'
  have hk : |arcK d t| ≤ 1 := by
    rw [arcK, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul, abs_le]
    obtain ⟨ha,hb⟩ := abs_le.mp hd'
    obtain ⟨hc,he⟩ := abs_lt.mp ht'
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ d+1 by linarith) (show 0 ≤ t+1 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr he.le)]
  have he : arcKernel n t d = arcK d t ^ n * arcKernel 0 t d := by
    unfold arcKernel
    ring
  rw [he,norm_mul,norm_pow,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hk)).trans
    ((hB (t,d) ⟨ht,hd⟩).trans (le_max_right _ _))

end
end Entropy
