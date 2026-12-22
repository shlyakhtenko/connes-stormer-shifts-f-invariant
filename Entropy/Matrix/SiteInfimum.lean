import Entropy.Matrix.TraceEnergy

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

def siteCost (v : H) (t : ℝ) (x : H →L[ℂ] H) : ℝ :=
  ‖v - x v‖ ^ 2 + t * traceEnergy f v (star x)

def siteInf (v : H) (B : VonNeumannAlgebra H) (t : ℝ) :=
  sInf (siteCost f v t '' (B : Set (H →L[ℂ] H)))

variable (v : H) (B : VonNeumannAlgebra H) {t : ℝ}

theorem cost_nonneg (ht : 0 ≤ t) (x : H →L[ℂ] H) : 0 ≤ siteCost f v t x :=
  add_nonneg (sq_nonneg _) (mul_nonneg ht (trace_energy_nonneg f v _))

theorem site_inf_le (ht : 0 ≤ t) (x : H →L[ℂ] H) (hx : x ∈ B) :
    siteInf f v B t ≤ siteCost f v t x :=
  csInf_le ⟨0,by rintro _ ⟨y,_,rfl⟩; exact cost_nonneg f v ht y⟩ ⟨x,hx,rfl⟩

theorem le_site_inf {c : ℝ} (h : ∀ x ∈ B, c ≤ siteCost f v t x) :
    c ≤ siteInf f v B t := by
  unfold siteInf
  refine le_csInf ⟨_,0,B.zero_mem,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem site_inf_anti (ht : 0 ≤ t) {L : VonNeumannAlgebra H} (h : B ≤ L) :
    siteInf f v L t ≤ siteInf f v B t :=
  le_site_inf f v B fun x hx => site_inf_le f v L ht x (h hx)

theorem adjoint_overlap (hv : ‖v‖ = 1) (x : H →L[ℂ] H) :
    1 ≤ ‖v - x v‖ + ‖star x v‖ := by
  have he : ⟪v,v - x v⟫_ℂ + ⟪star x v,v⟫_ℂ = 1 := by
    rw [inner_sub_right,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left,sub_add_cancel,inner_self_eq_norm_sq_to_K,hv]
    simp
  have hh := (norm_add_le ⟪v,v - x v⟫_ℂ ⟪star x v,v⟫_ℂ).trans
    (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  simpa only [he,norm_one,hv,one_mul,mul_one] using hh

theorem quadratic_floor {a b d u : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (hab : 1 ≤ a + b) (hu : b ^ 2 ≤ d * u) :
    t / (t+d) ≤ a ^ 2 + t * u := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hd
  have hs := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (a+b)^2 by nlinarith) (show 0 ≤ d*t by positivity)
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ t*(t+d) by positivity)
  nlinarith only [hs,hh,sq_nonneg (d*a-t*b)]

theorem site_inf_floor [Nonempty I] (hv : ‖v‖ = 1) (ht : 0 ≤ t) :
    t / (t + (Fintype.card I : ℝ) ^ 2) ≤ siteInf f v B t :=
  le_site_inf f v B fun x _ => quadratic_floor (by positivity) ht
    (adjoint_overlap v hv x) (trace_dominates f v (star x))

theorem trace_energy_scalar [Nonempty I] (hv : ‖v‖ = 1) (a : ℂ) :
    traceEnergy f v (a • (1 : H →L[ℂ] H)) = ‖a‖ ^ 2 := by
  have he := trace_energy_one f v
  rw [hv,one_pow] at he
  calc
    _ = ‖a‖ ^ 2 * traceEnergy f v 1 := by
      simp only [traceEnergy,ContinuousLinearMap.smul_apply,norm_smul,mul_pow,
        ← Finset.mul_sum,mul_div_assoc]
    _ = _ := by rw [he,mul_one]

theorem site_inf_ceiling [Nonempty I] (hv : ‖v‖ = 1) (ht : 0 ≤ t) :
    siteInf f v B t ≤ t / (1+t) := by
  let a : ℂ := ↑(1 / (1+t))
  apply (site_inf_le f v B ht (a • 1) (B.toStarSubalgebra.smul_mem B.one_mem a)).trans
  rw [siteCost,star_smul,star_one,trace_energy_scalar f v hv,norm_star,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    show v - a • v = (1-a) • v by rw [sub_smul,one_smul], norm_smul,hv,mul_one]
  simp only [a,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    sq_abs]
  have ht' : 0 < 1 + t := by positivity
  field_simp
  exact le_of_eq (by ring)

end
end Entropy
