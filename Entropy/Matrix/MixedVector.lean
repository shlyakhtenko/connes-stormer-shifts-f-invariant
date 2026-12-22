import Entropy.Matrix.AmplifiedFactor
import Entropy.Matrix.MixtureChain

namespace Entropy
open Matrix VonNeumannAlgebra WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 750000
variable {H I κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype κ] (v : H) (w : κ → H) (r : ℝ)
local notation "E" => PiLp 2 (fun _ : Option κ => H)

def mixedVector : E :=
  toLp 2 (fun i => Option.elim i ((Real.sqrt (1-r) : ℂ) • v) (fun k => (Real.sqrt r : ℂ) • w k))

omit [CompleteSpace H] in
theorem mixed_square (hr : r ∈ Set.Icc (0:ℝ) 1) (x : H →L[ℂ] H) :
    ‖amplify x (mixedVector v w r)‖^2 =
      (1-r) * ‖x v‖^2 + r * ∑ k, ‖x (w k)‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),PiLp.inner_apply,map_sum,Fintype.sum_option]
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ),amplify_apply,mixedVector,
    Option.elim_none,Option.elim_some,map_smul,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt hr.1,Real.sq_sqrt (sub_nonneg.mpr hr.2),Finset.mul_sum]

omit [CompleteSpace H] in
theorem mixed_norm (hr : r ∈ Set.Icc (0:ℝ) 1) (hv : ‖v‖ = 1)
    (hw : ∑ k, ‖w k‖^2 = 1) : ‖mixedVector v w r‖ = 1 := by
  have he := mixed_square v w r hr (1 : H →L[ℂ] H)
  change ‖mixedVector v w r‖^2 = (1-r) * ‖v‖^2 + r * ∑ k, ‖w k‖^2 at he
  rw [hv,hw] at he
  nlinarith [norm_nonneg (mixedVector v w r)]

variable [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
theorem mixed_cost (hr : r ∈ Set.Icc (0:ℝ) 1) (t : ℝ) (x : H →L[ℂ] H) :
    siteCost ((amplifyHom (Option κ)).comp f) (mixedVector v w r) t (amplify x) =
      mixtureCost f v w r t x := by
  let a := mixedVector v w r
  have h₀ := mixed_square v w r hr (1-x)
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply] at h₀
  have h₁ (i j : I) :
      ‖star (amplify x : E →L[ℂ] E) (siteUnit ((amplifyHom (Option κ)).comp f) i j a)‖^2 =
        (1-r) * ‖star x (siteUnit f i j v)‖^2 +
        r * ∑ k, ‖star x (siteUnit f i j (w k))‖^2 := by
    change ‖star (amplifyHom (H := H) (Option κ) x) _‖^2 = _
    rw [← map_star]
    exact mixed_square v w r hr (star x * siteUnit f i j)
  unfold mixtureCost siteCost traceEnergy
  have h₂ : ‖a - amplify x a‖^2 =
      (1-r) * ‖v - x v‖^2 + r * ∑ k, ‖w k - x (w k)‖^2 := h₀
  unfold a at h₂ h₁
  simp only [h₂,h₁,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
  rw [show (∑ i, ∑ j, ∑ k, ‖star x (siteUnit f i j (w k))‖^2) =
      ∑ k, ∑ i, ∑ j, ‖star x (siteUnit f i j (w k))‖^2 by
    rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  ring
end
end Entropy
