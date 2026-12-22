import Entropy.Matrix.DifferenceStar
import Entropy.Matrix.ProjectionEquation

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)

variable (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)


local notation "S" => orbitStandard M ξ hc hs
local notation "C" => tomitaDifference S
local notation "A" => tomitaSum S
local notation "B" => tomitaComplement S

omit [Nontrivial H] in
theorem difference_lift_product {x z w : H →L[ℂ] H} (hx : x ∈ M) (hsa : IsSelfAdjoint x)
    (hz : z ∈ M) (hw : w ∈ M.commutant) (he : C (star w ξ) = star z ξ) :
    C (z (x ξ)) = B (x (A (w ξ))) := by
  have ht := diff_on_algebra M ξ hc hs (M.mul_mem hz hx)
  have hu := diff_on_commutant M ξ hc hs (M.commutant.toStarSubalgebra.star_mem' hw)
  rw [star_star] at hu
  rw [star_mul,hsa.star_eq,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← he,hu] at ht
  exact ht

theorem bounded_equation (r : ℂ) (hr : r.re = 1)
    (b : H →L[ℂ] H) (hb : b ∈ M.commutant) (hsb : IsSelfAdjoint b) :
    ∃ x ∈ M, IsSelfAdjoint x ∧ ‖x‖ ≤ ‖b‖ ∧
      ∀ v : H, (2 : ℂ) • C (b (C v)) =
        star r • B (x (A v)) + r • A (x (B v)) := by
  obtain ⟨x,hx,hsa,hn,hp⟩ := projected_solution_scaled M ξ r hr b hb
  refine ⟨x,hx,hsa,hn,?_⟩
  have hd := separating_opposite_cyclic M ξ hs
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right]
  refine hd.induction_on₂ (p := fun v u =>
    2 * ⟪u,C (b (C v))⟫_ℂ =
      star r * ⟪u,B (x (A v))⟫_ℂ + r * ⟪u,A (x (B v))⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ v u
  intro w t
  obtain ⟨z,hz,hw,hzw⟩ := difference_lift M ξ hc hs w.val w.property
  obtain ⟨y,hy,ht,hyt⟩ := difference_lift M ξ hc hs t.val t.property
  have h := projected_equation M ξ r b x hb hsb hp
    (M.mul_mem (M.toStarSubalgebra.star_mem' hz) hy)
  have he : z * b = b * z := mem_commutant_iff.mp hb z hz
  have hr' (p q : H) : ⟪p,C q⟫_ℂ = ⟪q,C p⟫_ℂ := by
    apply (starRingEnd ℂ).injective
    rw [inner_conj_symm,inner_conj_symm,difference_inner]
  rw [star_mul,star_star,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.mul_apply z b,he,
    ContinuousLinearMap.mul_apply,← hw,← ht,hr' (b _),hr' (z _),difference_inner S (w.val ξ),
    difference_lift_product M ξ hc hs hx hsa hz w.property hzw,
    difference_lift_product M ξ hc hs hx hsa hy t.property hyt,
    complement_symmetric,← ContinuousLinearMap.adjoint_inner_right x,
    ← ContinuousLinearMap.star_eq_adjoint,hsa.star_eq,sum_proj_symmetric] at h
  exact h

end
end Entropy
