import Entropy.Matrix.PolarReduction
import Entropy.Matrix.ArcLimit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral

namespace Entropy
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (S : StandardSubspace H)
local notation "D" => tomitaOffset S
local notation "F" => tomitaAbsolute S

theorem arcSpec {d : ℝ} (hd : d ∈ spectrum ℝ D) : |d| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (spectrum.norm_le_norm_of_mem hd).trans (offset_contraction S)

theorem arcF_cont : Continuous arcF := by unfold arcF; fun_prop

theorem arcAbsolute : cfc arcF D = F := by
  have ha := offset_selfadjoint S
  symm
  apply (CFC.sqrt_eq_iff _ _ (tomita_square_nonneg S)
    (cfc_nonneg fun _ _ => Real.sqrt_nonneg _)).mpr
  change cfc arcF D * cfc arcF D = _
  rw [← cfc_mul _ _ _ arcF_cont.continuousOn arcF_cont.continuousOn]
  have he : cfc (fun x => arcF x * arcF x) D = cfc (fun x : ℝ => 1 - x*x) D := by
    apply cfc_congr
    intro x hx
    have h := arcSpec S hx
    dsimp only [arcF]
    have hx' : 0 ≤ 1-x^2 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [Real.mul_self_sqrt hx', sq]
  rw [he, cfc_sub (fun _ : ℝ => 1) (fun x => x*x) D, cfc_mul (fun x => x) (fun x => x) D, cfc_const (1:ℝ) D ha, map_one]
  change 1 - cfc (id : ℝ → ℝ) D * cfc (id : ℝ → ℝ) D = _
  rw [cfc_id ℝ D]
  exact (offset_identity S).symm.trans (CFC.sqrt_mul_sqrt_self _ (tomita_square_nonneg S))

variable {t : ℝ}

theorem arcDen_ne (ht : |t| < 1) : ∀ d ∈ spectrum ℝ D, 1+t*d ≠ 0 :=
  fun _ hd => (arcDen_pos (arcSpec S hd) ht).ne'

theorem arcInv (ht : |t| < 1) :
    cfc (fun d : ℝ => (1+t*d)⁻¹) D = diskInv S (t : ℂ) := by
  have ha := offset_selfadjoint S
  rw [cfc_inv _ _ (arcDen_ne S ht), cfc_add D (fun _ => 1) (fun x : ℝ => t*x), cfc_const_mul t (fun x => x), cfc_const (1:ℝ) D ha, map_one]
  change Ring.inverse (1 + t • cfc (id : ℝ → ℝ) D) = _
  rw [cfc_id ℝ D]
  simp [diskInv,diskDen,Complex.coe_smul]

theorem arcMap (ht : |t| < 1) :
    cfc (fun d : ℝ => arcK d t) D = diskMap S (t : ℂ) := by
  have ha := offset_selfadjoint S
  unfold arcK
  simp only [div_eq_mul_inv]
  rw [cfc_mul _ _ _ (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) (arcDen_ne S ht)),
    arcInv S ht, cfc_add D (fun x : ℝ => x) (fun _ => t), cfc_const t D ha, Algebra.algebraMap_eq_smul_one]
  change (cfc (id : ℝ → ℝ) D + t • 1) * _ = _
  rw [cfc_id ℝ D]
  simp [diskMap,diskNum,Complex.coe_smul]

theorem arcKernelCFC (n : ℕ) (ht : |t| < 1) :
    cfc (arcKernel n t) D =
      (arcF t)⁻¹ • (diskMap S (t:ℂ)^n * (diskInv S (t:ℂ) * F)) := by
  have ha := offset_selfadjoint S
  have hi : ContinuousOn (fun d => (1+t*d)⁻¹) (spectrum ℝ D) :=
    ContinuousOn.inv₀ (by fun_prop) (arcDen_ne S ht)
  have hk : ContinuousOn (fun d => arcK d t) (spectrum ℝ D) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (arcDen_ne S ht)
  have he : arcKernel n t = fun d =>
      (arcF t)⁻¹ * (arcK d t ^ n * ((1+t*d)⁻¹ * arcF d)) := by
    ext d
    unfold arcKernel
    rw [div_eq_mul_inv]
    ring
  rw [he, cfc_const_mul (arcF t)⁻¹ (fun d => arcK d t ^ n * ((1+t*d)⁻¹ * arcF d)) D ((hk.pow n).mul (hi.mul arcF_cont.continuousOn)),
    cfc_mul (fun d => arcK d t ^ n) (fun d => (1+t*d)⁻¹ * arcF d) D (hk.pow n) (hi.mul arcF_cont.continuousOn),
    cfc_mul _ _ D hi arcF_cont.continuousOn, cfc_pow _ n D hk ha,
    arcAbsolute, arcInv S ht, arcMap S ht]

end
end Entropy
