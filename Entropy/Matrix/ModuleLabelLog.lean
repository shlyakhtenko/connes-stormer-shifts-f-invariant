import Entropy.Matrix.ModuleLabelGraph
namespace Entropy
open Real Filter Topology Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000

theorem label_log_error (n : ℕ) {x M : ℝ} (hx : 0 ≤ x) (hm : x ≤ M) :
    |x * regularizedLog n (labelRatio x) - (-negMulLog x)| ≤ (1+M^2)/((n:ℝ)+1) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp
    positivity
  let u := (n:ℝ)+1
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≠ 0 := hu.ne'
  have h₁ : 1 + (n:ℝ)*labelRatio x = u*x*(1+1/(u*x))/(1+x) := by
    unfold labelRatio u
    field_simp
    ring
  have h₂ : 1 + (n:ℝ)*(1-labelRatio x) = u*(1+x/u)/(1+x) := by
    unfold labelRatio u
    field_simp
    ring
  have e : regularizedLog n (labelRatio x) =
      log x + log (1+1/(u*x)) - log (1+x/u) := by
    rw [regularizedLog,h₁,h₂,log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul hu' h.ne',log_mul hu' (by positivity)]
    ring
  have hl (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x*log (1+t) ∧ x*log (1+t) ≤ x*t := by
    refine ⟨mul_nonneg hx (log_nonneg (by linarith)),mul_le_mul_of_nonneg_left ?_ hx⟩
    linarith [log_le_sub_one_of_pos (show 0 < 1+t by linarith)]
  obtain ⟨a,b⟩ := hl (1/(u*x)) (by positivity)
  obtain ⟨c,d⟩ := hl (x/u) (by positivity)
  rw [show x*(1/(u*x)) = 1/u by field_simp] at b
  rw [show x*(x/u) = x^2/u by ring] at d
  have hm' := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hm 2) hu.le
  have hp : 0 ≤ M^2/u := by positivity
  have hp' : 0 ≤ 1/u := by positivity
  rw [e,negMulLog,add_div,abs_le]
  change _ ≤ _ ∧ _ ≤ 1/u + M^2/u
  constructor <;> linarith

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem label_log_cont (n : ℕ) : ContinuousOn (regularizedLog n) (Icc (0:ℝ) 1) := by
  apply (log_window_continuous n).congr
  intro x hx
  exact (log_window_regularization n hx).symm

theorem label_log_limit {ρ : H →L[ℂ] H} (hp : 0 ≤ ρ) :
    Tendsto (fun n => ρ * cfc (regularizedLog n) (cfc labelRatio ρ)) atTop
      (𝓝 (-cfc negMulLog ρ)) := by
  rcases subsingleton_or_nontrivial H with h|h
  · exact tendsto_const_nhds.congr (fun n => Subsingleton.elim _ _)
  have hs := IsSelfAdjoint.of_nonneg hp
  have ht : Tendsto (fun n : ℕ => (1+‖ρ‖^2)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro n
  have hm : MapsTo labelRatio (spectrum ℝ ρ) (Icc (0:ℝ) 1) :=
    fun _ hx => label_ratio_mem (spectrum_nonneg_of_nonneg hp hx)
  have hc := (label_log_cont n).comp (label_ratio_cont hp) hm
  have he := cfc_comp (regularizedLog n) labelRatio ρ hs
    ((label_log_cont n).mono (image_subset_iff.mpr hm)) (label_ratio_cont hp)
  rw [← he,← cfc_neg negMulLog ρ]
  have eq := cfc_mul (fun x : ℝ => x) (regularizedLog n ∘ labelRatio) ρ continuousOn_id hc
  rw [show cfc (fun t : ℝ => t) ρ = ρ from cfc_id ℝ ρ hs] at eq
  rw [← eq,← cfc_sub (fun t : ℝ => t * (regularizedLog n ∘ labelRatio) t) (fun t => -negMulLog t) ρ (continuousOn_id.mul hc) continuous_negMulLog.continuousOn.neg]
  apply norm_cfc_le (by positivity)
  intro x hx
  have hx' := spectrum_nonneg_of_nonneg hp hx
  have hu := spectrum.norm_le_norm_of_mem hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx'] at hu
  exact label_log_error n hx' hu
end
end Entropy
