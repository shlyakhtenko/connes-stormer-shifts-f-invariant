import Entropy.Matrix.PolarOperator
import Entropy.Matrix.IntertwineCompact
import Entropy.Matrix.ModuleLabelEntropy
namespace Entropy
open VonNeumannAlgebra Real
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem module_eta_intertwine {a b u : H →L[ℂ] H}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hu : b*u = u*a) :
    cfc negMulLog b * u = u * cfc negMulLog a := by
  let s := spectrum ℝ a ∪ spectrum ℝ b
  letI : CompactSpace s := isCompact_iff_compactSpace.mp
    ((spectrum.isCompact a).union (spectrum.isCompact b))
  exact ContinuousLinearMap.ext (cfc_intertwine_on a b u ha hb
    (fun x => congrArg (fun y : H →L[ℂ] H => y x) hu)
    (s := s) Set.subset_union_left Set.subset_union_right continuous_negMulLog.continuousOn)

theorem module_eta_mem (N : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (ha : IsSelfAdjoint a) (hm : a ∈ N) : cfc negMulLog a ∈ N := by
  rw [← commutant_commutant N,mem_commutant_iff]
  intro b hb
  exact (module_eta_intertwine ha ha (mem_commutant_iff.mp hb a hm)).symm

theorem module_eta_support {a p : H →L[ℂ] H}
    (ha : IsSelfAdjoint a) (hp : p*a = a) : p * cfc negMulLog a = cfc negMulLog a := by
  have h := module_eta_intertwine ha (IsSelfAdjoint.zero _) (u := 1-p)
    (by rw [zero_mul,sub_mul,one_mul,hp,sub_self])
  rw [cfc_apply_zero,negMulLog_zero,map_zero,zero_mul,sub_mul,one_mul] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem module_eta_polar (N : VonNeumannAlgebra H) (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ)
    (htr : ∀ x ∈ N, ∀ y ∈ N, T (x*y) = T (y*x))
    (x : H →L[ℂ] H) (hx : x ∈ N) :
    T (cfc negMulLog (star x*x)) = T (cfc negMulLog (x*star x)) := by
  obtain ⟨u,hu,hx',hp,_⟩ := polar_operator N x hx
  let r := CFC.abs x
  have hr : star r = r := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg x)).star_eq
  have ha := IsSelfAdjoint.of_nonneg (star_mul_self_nonneg x)
  have hb := IsSelfAdjoint.of_nonneg (mul_star_self_nonneg x)
  have h₁ : (star u*u)*r = r := by rw [hp,sub_mul,one_mul,(regular_domain hr).2.1,sub_zero]
  have h₂ : r*(star u*u) = r := by rw [hp,mul_sub,mul_one,(regular_domain hr).1,sub_zero]
  have h₃ : (star u*u)*(star x*x) = star x*x := by
    rw [← CFC.abs_mul_abs x,← mul_assoc,h₁]
  have h₄ : (u*star u)*(x*star x) = x*star x := by
    rw [← mul_assoc,← hx',← mul_assoc,mul_assoc u (star u) u,mul_assoc u,h₁]
  have h₅ : (x*star x)*u = u*(star x*x) := by
    rw [← CFC.abs_mul_abs x]
    change (x*star x)*u = u*(r*r)
    have hstar : star x = r * star u := by
      simpa only [star_mul,hr] using (congrArg star (show u*r = x from hx')).symm
    rw [hstar,mul_assoc,mul_assoc,h₂,← mul_assoc u,hx']
  have hi := module_eta_intertwine ha hb h₅
  have hm := module_eta_mem N hb (N.mul_mem hx (N.toStarSubalgebra.star_mem' hx))
  calc
    _ = T (star u * (cfc negMulLog (x*star x) * u)) := by
      rw [hi,← mul_assoc,module_eta_support ha h₃]
    _ = T (u * (star u * cfc negMulLog (x*star x))) := by
      rw [← mul_assoc,htr _ (N.mul_mem (N.toStarSubalgebra.star_mem' hu) hm) u hu]
    _ = _ := by rw [← mul_assoc,module_eta_support hb h₄]
end
end Entropy
