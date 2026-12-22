import Entropy.Matrix.ModularContraction
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral

namespace Entropy
open Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
def spectralBlend (s x : ℝ) := s*x + (1-s)*(1-x)
def spectralSlope (s x : ℝ) := (2*x-1) / spectralBlend s x

theorem spectral_blend_pos {s x : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < spectralBlend s x := by
  unfold spectralBlend
  rcases hx.1.eq_or_lt with h|h
  · rw [← h]; simpa using sub_pos.mpr hs.2
  exact add_pos_of_pos_of_nonneg (mul_pos hs.1 h)
    (mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr hx.2))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : H →L[ℂ] H) (hu : 0 ≤ U) (hv : U ≤ 1)

include hu hv in
theorem positive_contraction_spectrum : spectrum ℝ U ⊆ Icc (0:ℝ) 1 := by
  intro x hx
  exact ⟨spectrum_nonneg_of_nonneg hu hx,
    (le_algebraMap_iff_spectrum_le (r := (1:ℝ)) hu.isSelfAdjoint).mp (by simpa using hv) x hx⟩

include hu hv in
theorem contraction_pencil {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ W : H →L[ℂ] H, (U + ((1-s)/s) • (1-U)) * W = 1 ∧
      U * W = s • (1 : H →L[ℂ] H) + (s*(1-s)) • cfc (spectralSlope s) U := by
  have hp (x : ℝ) (hx : x ∈ spectrum ℝ U) :=
    spectral_blend_pos hs (positive_contraction_spectrum U hu hv hx)
  let w := fun x => s / spectralBlend s x
  have hw : ContinuousOn w (spectrum ℝ U) :=
    continuousOn_const.div (by unfold spectralBlend; fun_prop) (fun x hx => (hp x hx).ne')
  have hk : ContinuousOn (spectralSlope s) (spectrum ℝ U) :=
    ContinuousOn.div (by fun_prop) (by unfold spectralBlend; fun_prop) (fun x hx => (hp x hx).ne')
  let d := fun x : ℝ => x + ((1-s)/s)*(1-x)
  have ha := hu.isSelfAdjoint
  have hd : cfc d U = U + ((1-s)/s) • (1-U) := by
    unfold d
    rw [cfc_add U (fun x : ℝ => x) (fun x => ((1-s)/s)*(1-x)) continuousOn_id (by fun_prop),
      cfc_const_mul _ (fun x : ℝ => 1-x) U (by fun_prop),
      cfc_sub (fun _ : ℝ => 1) (fun x => x) U continuousOn_const continuousOn_id,
      cfc_const_one ℝ U ha,cfc_id' ℝ U ha]
  refine ⟨cfc w U,?_,?_⟩
  · rw [← hd,← cfc_mul d w U (by unfold d; fun_prop) hw,← cfc_const_one ℝ U ha]
    apply cfc_congr
    intro x hx
    have h := hp x hx
    have h₀ := hs.1
    dsimp only [d,w]
    field_simp
    unfold spectralBlend
    ring
  have he : U * cfc w U = cfc (fun x => x * w x) U := by
    rw [cfc_mul (fun x : ℝ => x) w U continuousOn_id hw,cfc_id' ℝ U ha]
  rw [he,← cfc_const_mul _ _ U hk]
  have h1 : cfc (fun _ : ℝ => s) U = s • (1 : H →L[ℂ] H) := by
    rw [cfc_const s U ha,Algebra.algebraMap_eq_smul_one]
  rw [← h1,← cfc_add U (fun _ : ℝ => s) (fun x => s*(1-s)*spectralSlope s x) continuousOn_const (continuousOn_const.mul hk)]
  apply cfc_congr
  intro x hx
  have h := hp x hx
  dsimp only [w,spectralSlope]
  field_simp
  unfold spectralBlend
  ring

end
end Entropy
