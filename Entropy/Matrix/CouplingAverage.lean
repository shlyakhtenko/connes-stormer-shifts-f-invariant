import Entropy.Matrix.MirrorAverage
import Entropy.Matrix.MarginalExtension

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem coupling_average [Nontrivial H]
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω w : K)
    (hd : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
    (hφ : ∀ a, ⟪Ω,π a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ)
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0) (hb : B ≤ stateCentralizer M ξ)
    (hx : stateEigen M ξ t x) (hw : ⟪π ⟨x,hx.1⟩ Ω,w⟫_ℂ ≠ 0)
    (hm : ∀ u : M.toStarSubalgebra, u.val ∈ B → u.val ∈ unitary (H →L[ℂ] H) →
      ∃ b ∈ unitary (K →L[ℂ] K), (∀ a, π a*b = b*π a) ∧ π u Ω = b Ω ∧ π u w = b w) :
    ∃ z, stateEigen M ξ t z ∧ z ≠ 0 ∧ z ∈ B.commutant := by
  obtain ⟨V,_,hv,hi⟩ := marginal_isometry (A := vnData M) M.toStarSubalgebra.subtype
    π ξ Ω hd hφ
  have h (a : M.toStarSubalgebra) : ⟪a.val ξ,V.adjoint w⟫_ℂ = ⟪π a Ω,w⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun z => ⟪z,w⟫_ℂ) ((hi a ξ).trans (congrArg (π a) hv))
  apply coefficient_average M B ξ hsep hb hx (V.adjoint w) ((h ⟨x,hx.1⟩).trans_ne hw)
  intro u hu hU a ha
  let d : M.toStarSubalgebra := ⟨u,((stateCentralizer_iff M ξ u).mp (hb hu)).1⟩
  let e : M.toStarSubalgebra := ⟨a,ha⟩
  obtain ⟨b,hb',hc,hΩ,hw'⟩ := hm (star d) (B.toStarSubalgebra.star_mem' hu)
    (show star u ∈ unitary (H →L[ℂ] H) from ⟨by rw [star_star,hU.2],by rw [star_star,hU.1]⟩)
  change ⟪(d*e*star d).val ξ,V.adjoint w⟫_ℂ = ⟪e.val ξ,V.adjoint w⟫_ℂ
  rw [h,h,map_mul,map_mul,mul_assoc,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,ContinuousLinearMap.mul_apply,hΩ,hw',← ContinuousLinearMap.mul_apply,hc,
    ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.mul_apply,hb'.1,
    ContinuousLinearMap.one_apply]

end
end Entropy
