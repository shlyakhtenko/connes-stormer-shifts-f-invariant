import Entropy.Matrix.SpectralPencil

namespace Entropy
open Set MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
def logWindow (a b x : ℝ) := Real.log (spectralBlend b x) - Real.log (spectralBlend a x)

theorem slope_integral {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ s in Icc a b, spectralSlope s x) = logWindow a b x := by
  have hp (s : ℝ) (hs : s ∈ Icc a b) :=
    spectral_blend_pos (show s ∈ Ioo (0:ℝ) 1 from ⟨ha.trans_le hs.1,hs.2.trans_lt hb⟩) hx
  have hd (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt (fun u => Real.log (spectralBlend u x)) (spectralSlope s x) s := by
    rw [uIcc_of_le hab] at hs
    have he : HasDerivAt (fun u => spectralBlend u x) (2*x-1) s := by
      convert (((hasDerivAt_id' s).mul_const x).add
        (((hasDerivAt_id' s).const_sub 1).mul_const (1-x))) using 1
      ring
    exact he.log (hp s hs).ne'
  have hc : ContinuousOn (fun s => spectralSlope s x) (Icc a b) :=
    continuousOn_const.div (by unfold spectralBlend; fun_prop) (fun s hs => (hp s hs).ne')
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc.integrableOn_Icc)]
  rfl

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : H →L[ℂ] H) (hu : 0 ≤ U) (hv : U ≤ 1)

include hu hv in
theorem spectral_log_window {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    IntegrableOn (fun s => cfc (spectralSlope s) U) (Icc a b) ∧
    (∫ s in Icc a b, cfc (spectralSlope s) U) = cfc (logWindow a b) U := by
  have hx := positive_contraction_spectrum U hu hv
  have hc : ContinuousOn (Function.uncurry spectralSlope) (Icc a b ×ˢ spectrum ℝ U) := by
    change ContinuousOn (fun z : ℝ × ℝ => (2*z.2-1) / spectralBlend z.1 z.2) _
    apply ContinuousOn.div (by fun_prop) (by unfold spectralBlend; fun_prop)
    intro z hz
    exact (spectral_blend_pos (s := z.1) ⟨ha.trans_le hz.1.1,hz.1.2.trans_lt hb⟩ (hx hz.2)).ne'
  let d := min a (1-b)
  have hd : 0 < d := lt_min ha (sub_pos.mpr hb)
  have hg : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ x ∈ spectrum ℝ U, ‖spectralSlope s x‖ ≤ 1/d := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    intro x h
    obtain ⟨hl,hr⟩ := hx h
    have hm : d ≤ spectralBlend s x := by
      have h₁ : d ≤ s := (min_le_left _ _).trans hs.1
      have h₂ : d ≤ 1-s := (min_le_right _ _).trans (sub_le_sub_left hs.2 _)
      unfold spectralBlend
      nlinarith [mul_le_mul_of_nonneg_right h₁ hl,mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hr)]
    rw [Real.norm_eq_abs,spectralSlope,abs_div,abs_of_pos (hd.trans_le hm)]
    exact div_le_div₀ zero_le_one (abs_le.mpr ⟨by linarith,by linarith⟩) hd hm
  have hi : HasFiniteIntegral (fun _ : ℝ => 1/d) (volume.restrict (Icc a b)) :=
    (show IntegrableOn (fun _ : ℝ => 1/d) (Icc a b) from continuousOn_const.integrableOn_Icc).hasFiniteIntegral
  refine ⟨integrableOn_cfc measurableSet_Icc spectralSlope _ U hc hg hi hu.isSelfAdjoint,?_⟩
  rw [← cfc_setIntegral measurableSet_Icc spectralSlope _ U hc hg hi hu.isSelfAdjoint]
  exact cfc_congr (fun _ h => slope_integral ha hb hab (hx h))

end
end Entropy
