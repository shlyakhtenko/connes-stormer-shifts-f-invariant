import Entropy.Matrix.PolarDomain
import Entropy.Matrix.MarginalExtension

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (a : H →L[ℂ] H)

omit [CompleteSpace H] in
theorem dense_cancel {d : H →L[ℂ] H} (hd : DenseRange d)
    {b c : H →L[ℂ] H} (he : b*d = c*d) : b = c := by
  apply ContinuousLinearMap.ext
  intro x
  refine hd.induction_on (p := fun y => b y = c y) x (isClosed_eq b.continuous c.continuous) ?_
  intro y
  exact congrArg (fun t : H →L[ℂ] H => t y) he

theorem polar_operator (ha : a ∈ M) :
    ∃ u ∈ M, u*CFC.abs a = a ∧ star u*u = 1 - (CFC.abs a).ker.starProjection ∧
      u*(star u*u) = u := by
  let r := CFC.abs a
  let p := r.ker.starProjection
  let d := r+p
  have hr : star r = r := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg a)).star_eq
  obtain ⟨hz,hz',hpp,hp,hd⟩ := regular_domain hr
  have hrr : r*r = star a*a := CFC.abs_mul_abs a
  let u := a.toLinearMap.extendOfNorm d.toLinearMap
  have hu : u*d = a := by
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.extendOfNorm_eq (f := a.toLinearMap) (e := d.toLinearMap)
      hd ⟨1,fun b => by rw [one_mul]; exact polar_bound a hr hp hz hz' hpp hrr b⟩ x
  have hm : u ∈ M := by
    have hrm := absolute_mem M a ha
    have hdm : d ∈ M := M.add_mem hrm (kernel_projection_mem M r hrm)
    rw [← commutant_commutant M,mem_commutant_iff]
    intro b hb
    apply dense_cancel hd
    rw [mul_assoc,mul_assoc,← mem_commutant_iff.mp hb d hdm,← mul_assoc u d,hu,
      mem_commutant_iff.mp hb a ha]
  have hds : star d = d := by unfold d; rw [star_add,hr,hp]
  have hu' := congrArg star hu
  rw [star_mul,hds] at hu'
  have hs : star u*u = 1-p := by
    have he : d*(star u*u)*d = d*(1-p)*d := by
      rw [← mul_assoc,hu',mul_assoc,hu,← hrr]
      unfold d
      rw [mul_sub,mul_one,add_mul,hz,hpp,zero_add,add_sub_cancel_right,mul_add,hz,add_zero]
    have he' := congrArg star (dense_cancel hd he)
    rw [star_mul,star_mul,star_mul,star_star,hds,star_sub,star_one,hp] at he'
    exact dense_cancel hd he'
  have hup : u*p = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul,hp,mul_assoc,← mul_assoc (star u) u,hs,sub_mul,one_mul,hpp,sub_self,mul_zero]
  refine ⟨u,hm,?_,hs,by rw [hs,mul_sub,mul_one,hup,sub_zero]⟩
  unfold d at hu
  rw [mul_add,hup,add_zero] at hu
  exact hu

end
end Entropy
