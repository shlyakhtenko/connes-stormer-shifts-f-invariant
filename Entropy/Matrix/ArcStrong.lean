import Entropy.Matrix.ArcIntegral

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S


theorem arcOpBound (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    ‖cfc (arcMean n s) D‖ ≤ Real.pi := by
  apply norm_cfc_le Real.pi_pos.le
  intro d hd
  rw [Real.norm_eq_abs]
  exact arcMean_bound n (arcSpec S hd) hs hs'

theorem arcMomentBound (n : ℕ) : |arcMoment n| ≤ Real.pi :=
  arcBound n le_rfl (by norm_num) le_rfl

theorem arcGood : ∀ᶠ s in 𝓝[<] (1:ℝ), 0 ≤ s ∧ s < 1 :=
  (mem_nhdsWithin_of_mem_nhds (le_mem_nhds zero_lt_one) : Set.Ici (0:ℝ) ∈ 𝓝[<] 1)
    |> fun h => inter_mem h self_mem_nhdsWithin

theorem arcRangeLimit (n : ℕ) : Tendsto
    (fun s => (cfc (arcMean n s) D - arcMoment n • (1 : H →L[ℂ] H)) * F)
    (𝓝[<] 1) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [arcGood, arcUniform n (half_pos hε)] with s hs he
  have hc := (arcIntegral S n hs.1 hs.2).1
  have ha := offset_selfadjoint S
  have hb : ‖cfc (fun d => (arcMean n s d - arcMoment n)*arcF d) D‖ ≤ ε/2 := by
    apply norm_cfc_le (half_pos hε).le
    intro d hd
    dsimp only
    rw [Real.norm_eq_abs,mul_comm]
    exact (he d (abs_le.mp (arcSpec S hd))).le
  rw [cfc_mul (fun d => arcMean n s d - arcMoment n) arcF D (hc.sub continuousOn_const)
    arcF_cont.continuousOn, cfc_sub (arcMean n s) (fun _ => arcMoment n) D hc,
    cfc_const _ D ha, Algebra.algebraMap_eq_smul_one, arcAbsolute] at hb
  rw [dist_zero_right]
  exact hb.trans_lt (half_lt_self hε)

theorem arcStrong (n : ℕ) (v : H) : Tendsto
    (fun s => cfc (arcMean n s) D v) (𝓝[<] 1) (𝓝 (arcMoment n • v)) := by
  let L := fun s => cfc (arcMean n s) D - arcMoment n • (1 : H →L[ℂ] H)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := Real.pi_pos
  obtain ⟨y,hy⟩ := (absolute_dense S).exists_dist_lt v (show 0 < ε / (4 * Real.pi) by positivity)
  have ht : Tendsto (fun s => L s (F y)) (𝓝[<] 1) (𝓝 0) := by
    have ht := (show Continuous (fun A : H →L[ℂ] H => A y) by fun_prop).continuousAt.tendsto.comp (arcRangeLimit S n)
    simpa only [Function.comp_def,ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply] using ht
  filter_upwards [arcGood, ht.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with s hs h
  rw [dist_zero_right] at h
  have hb : ‖L s‖ ≤ 2 * Real.pi := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, two_mul]
    exact add_le_add (arcOpBound S n hs.1 hs.2) (arcMomentBound n)
  rw [dist_eq_norm] at hy ⊢
  change ‖L s v‖ < ε
  calc
    _ = ‖L s (v - F y) + L s (F y)‖ := by rw [map_sub,sub_add_cancel]
    _ ≤ ‖L s (v - F y)‖ + ‖L s (F y)‖ := norm_add_le _ _
    _ ≤ 2 * Real.pi * ‖v - F y‖ + ‖L s (F y)‖ :=
      add_le_add_left (((L s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) _
    _ < ε := by nlinarith [(lt_div_iff₀ (by positivity : 0 < 4 * Real.pi)).mp hy]

end
end Entropy
