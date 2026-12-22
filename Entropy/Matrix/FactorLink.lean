import Entropy.Matrix.PolarOperator
import Entropy.Matrix.FactorCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H}

theorem factor_link
    (hf : ∀ a ∈ M, a ∈ M.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : p ∈ M) (hq : q ∈ M) (hp' : p ≠ 0) (hq' : q ≠ 0)
    (ps : star p = p) (qs : star q = q) (pp : p*p = p) (qq : q*q = q) :
    ∃ v ∈ M, v ≠ 0 ∧ v*(star v*v) = v ∧ v*p = v ∧ q*v = v := by
  obtain ⟨a,ha,hn⟩ : ∃ a ∈ M, q*a*p ≠ 0 := by
    by_contra! h
    obtain ⟨c,hc⟩ := factor_corner M hf hp hp' hq (by
      intro a ha
      have he := congrArg star (h (star a) (M.toStarSubalgebra.star_mem' ha))
      rw [star_mul,star_mul,star_star,ps,qs,star_zero,← mul_assoc] at he
      exact (h a ha).trans he.symm)
    have he := h 1 M.one_mem
    rw [mul_one,hc,smul_mul_assoc,pp] at he
    exact hq' (hc.trans he)
  let x := q*a*p
  obtain ⟨v,hv,he,hs,hi⟩ := polar_operator M x (M.mul_mem (M.mul_mem hq ha) hp)
  have hxp : x*p = x := by unfold x; rw [mul_assoc,pp]
  have hqx : q*x = x := by unfold x; simp only [← mul_assoc,qq]
  have h₀ : CFC.abs x*(1-p) = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul,(IsSelfAdjoint.of_nonneg (CFC.abs_nonneg x)).star_eq,mul_assoc,
      ← mul_assoc (CFC.abs x),CFC.abs_mul_abs,mul_assoc (star x),
      mul_sub x,mul_one,hxp,sub_self,mul_zero,mul_zero]
  have hk : (CFC.abs x).ker.starProjection*(1-p) = 1-p := by
    ext u
    exact Submodule.starProjection_eq_self_iff.mpr
      (show CFC.abs x ((1-p) u) = 0 from congrArg (fun t : H →L[ℂ] H => t u) h₀)
  have hvp : v*p = v := by
    have h : v*(1-p) = 0 := by
      calc
        _ = v*(star v*v)*(1-p) := by rw [hi]
        _ = 0 := by rw [mul_assoc,hs,sub_mul,one_mul,hk,sub_self,mul_zero]
    rw [mul_sub,mul_one,sub_eq_zero] at h
    exact h.symm
  refine ⟨v,hv,fun h => hn (by change x = 0; rw [← he,h,zero_mul]),hi,hvp,?_⟩
  have hr := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg x)).star_eq
  obtain ⟨hz,_,_,_,hd⟩ := regular_domain hr
  have hvz : v*(CFC.abs x).ker.starProjection = 0 := by
    have h := hi
    rw [hs,mul_sub,mul_one] at h
    exact sub_eq_self.mp h
  apply dense_cancel hd
  rw [mul_assoc,mul_add,he,hvz,add_zero,hqx]

end
end Entropy
