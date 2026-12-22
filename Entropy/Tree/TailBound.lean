import Entropy.Tree.StripContraction
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Entropy
open MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type} {η ξ : H}

theorem commuting_test_bound (T B : H →L[ℂ] H) (hB : ‖B‖ ≤ 1) (hc : Commute B T)
    (he : ‖η‖ = 1) (hx : ‖ξ‖ = 1) :
    ‖⟪η,B η⟫_ℂ - ⟪ξ,B ξ⟫_ℂ‖ ≤ ‖η - T ξ‖ + ‖T.adjoint η - ξ‖ := by
  have ec : B (T ξ) = T (B ξ) := DFunLike.congr_fun hc.eq ξ
  have e : ⟪η,B η⟫_ℂ - ⟪ξ,B ξ⟫_ℂ =
      ⟪η,B (η - T ξ)⟫_ℂ + ⟪T.adjoint η - ξ,B ξ⟫_ℂ := by
    rw [map_sub,inner_sub_right,ec,inner_sub_left,ContinuousLinearMap.adjoint_inner_left]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_)
    ((norm_inner_le_norm _ _).trans ?_))
  · rw [he,one_mul]
    exact (B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hB)
  · apply mul_le_of_le_one_right (norm_nonneg _)
    exact (B.le_opNorm _).trans (by rw [hx,mul_one]; exact hB)

theorem adjoint_on_unit_limit (T : ℕ → H →L[ℂ] H) (ht : ∀ n, ‖T n‖ ≤ 1)
    (he : ‖η‖ = 1) (hx : ‖ξ‖ = 1)
    (h : Tendsto (fun n => T n ξ) atTop (nhds η)) :
    Tendsto (fun n => (T n).adjoint η) atTop (nhds ξ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h (ε^2/2) (by positivity)] with n hn
  rw [dist_eq_norm]
  rw [dist_comm,dist_eq_norm] at hn
  have ha : ‖(T n).adjoint η‖ ≤ 1 := by
    apply ((T n).adjoint.le_opNorm _).trans
    rw [he,mul_one,LinearIsometryEquiv.norm_map]
    exact ht n
  have hb := (Complex.re_le_norm ⟪η,η - T n ξ⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [inner_sub_right,inner_self_eq_norm_sq_to_K,he,one_mul] at hb
  simp [Complex.sub_re] at hb
  have hc := norm_sub_sq (𝕜 := ℂ) ((T n).adjoint η) ξ
  rw [ContinuousLinearMap.adjoint_inner_left,hx] at hc
  change _ = _ - 2 * Complex.re _ + _ at hc
  nlinarith [norm_nonneg ((T n).adjoint η)]

def tailCalculus (F : Set G) (μ ν : Measure (Set G)) (η ξ : H) (T : H →L[ℂ] H) :=
  ∀ b : Set G → ℝ, Measurable b → (∀ S, 0 ≤ b S ∧ b S ≤ 1) →
    (∀ S U : Set G, (∀ x ∉ F, x ∈ S ↔ x ∈ U) → b S = b U) →
    ∃ B : H →L[ℂ] H, ‖B‖ ≤ 1 ∧ Commute B T ∧
      (↑(∫ S, b S ∂μ) : ℂ) = ⟪η,B η⟫_ℂ ∧ (↑(∫ S, b S ∂ν) : ℂ) = ⟪ξ,B ξ⟫_ℂ

theorem uniform_tail_bound {I : Type} [MeasurableSpace I] (ρ : Measure I)
    (F : ℕ → Set G) (μ ν : I → Measure (Set G)) (T : ℕ → H →L[ℂ] H)
    (he : ‖η‖ = 1) (hx : ‖ξ‖ = 1)
    (h₁ : Tendsto (fun n => T n ξ) atTop (nhds η))
    (ht : ∀ n, ‖T n‖ ≤ 1)
    (hc : ∀ᵐ i ∂ρ, ∀ n, tailCalculus (F n) (μ i) (ν i) η ξ (T n)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ᵐ i ∂ρ, ∀ n, tailTests (F n) (μ i) (ν i) (ε n) := by
  have h₂ := adjoint_on_unit_limit T ht he hx h₁
  refine ⟨fun n => ‖η - T n ξ‖ + ‖(T n).adjoint η - ξ‖,?_,?_⟩
  · simpa using ((tendsto_const_nhds (x := η)).sub h₁).norm.add
      (h₂.sub (tendsto_const_nhds (x := ξ))).norm
  filter_upwards [hc] with i hi
  intro n b hb hprob htail
  obtain ⟨B,hB,hcomm,e,d⟩ := hi n b hb hprob htail
  have k := commuting_test_bound (T n) B hB hcomm he hx
  rwa [← e,← d,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at k

end
end Entropy
