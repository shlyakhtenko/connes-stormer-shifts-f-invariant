import Entropy.Matrix.SpectralCut
import Entropy.Matrix.MarginalExtension

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (a : H →L[ℂ] H)

theorem absolute_mem (ha : a ∈ M) : CFC.abs a ∈ M := by
  rw [← commutant_commutant M,mem_commutant_iff]
  intro b hb
  exact ((show Commute a b from mem_commutant_iff.mp hb a ha).cfcAbs_right
    (mem_commutant_iff.mp (M.commutant.toStarSubalgebra.star_mem' hb) a ha)).eq

theorem regular_domain {r : H →L[ℂ] H} (hr : star r = r) :
    let p := r.ker.starProjection
    r*p = 0 ∧ p*r = 0 ∧ p*p = p ∧ star p = p ∧ DenseRange (r+p) := by
  intro p
  have hp : star p = p := (isSelfAdjoint_starProjection _).star_eq
  have hpp : p*p = p := r.ker.isIdempotentElem_starProjection
  have hz : r*p = 0 := ContinuousLinearMap.ext fun x =>
    (show p x ∈ r.ker from Submodule.starProjection_apply_mem _ x)
  have hz' : p*r = 0 := by simpa only [star_mul,hr,hp,star_zero] using congrArg star hz
  refine ⟨hz,hz',hpp,hp,?_⟩
  have hk : (r+p).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change (r+p) x = 0 at hx
    have h := congrArg p hx
    rw [← ContinuousLinearMap.mul_apply,mul_add,hz',hpp,zero_add,map_zero] at h
    rw [ContinuousLinearMap.add_apply,h,add_zero] at hx
    exact (Submodule.starProjection_eq_self_iff.mpr (show x ∈ r.ker from hx)).symm.trans h
  have h := (r+p).orthogonal_ker
  rw [hk,← ContinuousLinearMap.star_eq_adjoint,star_add,hr,hp] at h
  intro x
  change x ∈ (r+p).range.topologicalClosure
  rw [← h]
  simp

theorem polar_bound {p r : H →L[ℂ] H} (hr : star r = r) (hp : star p = p)
    (hz : r*p = 0) (hz' : p*r = 0) (hpp : p*p = p) (ha : r*r = star a*a)
    (u : H) : ‖a u‖ ≤ ‖(r+p) u‖ := by
  have h (x : H →L[ℂ] H) : ‖x u‖^2 = (⟪u,(star x*x) u⟫_ℂ).re := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he : star (r+p)*(r+p) = star a*a + star p*p := by
    simp only [star_add,hr,hp,add_mul,mul_add,hz,hz',hpp,ha,zero_add,add_zero]
  rw [h,h,he,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,← h,← h]
  exact le_add_of_nonneg_right (sq_nonneg _)

end
end Entropy
