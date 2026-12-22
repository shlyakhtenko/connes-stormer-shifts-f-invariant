import Entropy.Matrix.LeastVector

namespace Entropy
open Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)
  {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
  (hc : u ∈ stateCentralizer M ξ)

include hu hc in
theorem conjugate_vector_norm (a : H →L[ℂ] H) (ha : a ∈ M) :
    ‖(u * a * star u) ξ‖ = ‖a ξ‖ := by
  have hu' := ((stateCentralizer_iff M ξ u).mp hc)
  have h : star (u * a * star u) * (u * a * star u) = u * (star a * a * star u) := by
    rw [star_mul,star_mul,star_star]
    simp only [mul_assoc]
    rw [← mul_assoc (star u) u,hu.1,one_mul]
  have he := hu'.2 (star a * a * star u)
    (M.mul_mem (M.mul_mem (M.toStarSubalgebra.star_mem' ha) ha)
      (M.toStarSubalgebra.star_mem' hu'.1))
  rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (star a * a * star u),
    mul_assoc (star a * a),hu.1,mul_one] at he
  have hh (x : H →L[ℂ] H) : ‖x ξ‖^2 = (⟪ξ,(star x * x) ξ⟫_ℂ).re := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),hh,hh,h,he]

include hu hc in
theorem conjugate_vector_closure (S : Set (H →L[ℂ] H))
    (hs : ∀ y ∈ S, y ∈ M ∧ u * y * star u ∈ S)
    (a : H →L[ℂ] H) (ha : a ∈ M)
    (he : a ξ ∈ closure ((fun y : H →L[ℂ] H => y ξ) '' S)) :
    (u * a * star u) ξ ∈ closure ((fun y : H →L[ℂ] H => y ξ) '' S) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp he ε hε
  refine ⟨_,⟨_,(hs y hy).2,rfl⟩,?_⟩
  have h := conjugate_vector_norm M ξ hu hc (a-y)
    (M.toStarSubalgebra.sub_mem ha (hs _ hy).1)
  rw [mul_sub,sub_mul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply] at h
  rw [dist_eq_norm,h]
  exact (dist_eq_norm _ _).symm.trans_lt hd

theorem commute_of_unitaries (B : VonNeumannAlgebra H) (z : H →L[ℂ] H)
    (h : ∀ b ∈ B, b ∈ unitary (H →L[ℂ] H) → Commute b z) : z ∈ B.commutant := by
  apply mem_commutant_iff.mpr
  intro a ha
  have hall (x : B.toStarSubalgebra) : Commute x.val z := by
    have hs : x ∈ Submodule.span ℂ (unitary B.toStarSubalgebra : Set B.toStarSubalgebra) :=
      (CStarAlgebra.span_unitary B.toStarSubalgebra).symm ▸ Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem b hb =>
      exact h b.val b.property ⟨congrArg Subtype.val hb.1,congrArg Subtype.val hb.2⟩
    | zero => exact Commute.zero_left _
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul c x _ hx => exact hx.smul_left c
  exact (hall ⟨a,ha⟩).eq

end
end Entropy
