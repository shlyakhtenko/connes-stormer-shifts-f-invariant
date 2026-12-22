import Entropy.Matrix.GraphRate

namespace Entropy
noncomputable section
open scoped InnerProductSpace
variable {H K A : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [AddCommGroup A] [Module ℂ A]

theorem orbit_extension (e : A →ₗ[ℂ] H) (f : A →ₗ[ℂ] K) (hn : ∀ x, ‖f x‖ = ‖e x‖) :
    ∃ P : H →L[ℂ] K, (∀ x, P (e x) = f x) ∧
      ∀ (z : K) (y : H), y ∈ LinearMap.range e →
        (∀ x, ⟪z,f x⟫_ℂ = ⟪y,e x⟫_ℂ) → ContinuousLinearMap.adjoint P z = y := by
  let S := (LinearMap.range e).topologicalClosure
  letI : CompleteSpace S := (LinearMap.range e).isClosed_topologicalClosure.completeSpace_coe
  let u : A →ₗ[ℂ] S := e.codRestrict S (fun x => (LinearMap.range e).le_topologicalClosure
    (LinearMap.mem_range_self e x))
  have hd : DenseRange u := by
    intro y
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp
      (show y.val ∈ closure (Set.range e) from y.property) ε hε
    exact ⟨u x,Set.mem_range_self x,hx⟩
  let T := f.extendOfNorm u
  have ht (x : A) : T (u x) = f x :=
    LinearMap.extendOfNorm_eq (f := f) (e := u) hd ⟨1,fun a => by rw [hn,one_mul]; exact le_rfl⟩ x
  let P := T.comp S.orthogonalProjection
  have hp (x : S) : P x.val = T x := by
    change T (S.orthogonalProjection x.val) = _
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
  refine ⟨P,fun x => (hp (u x)).trans (ht x),?_⟩
  intro z y hy he
  have hh (w : S) : ⟪z,T w⟫_ℂ = ⟪y,w.val⟫_ℂ := by
    refine hd.induction_on (p := fun a => ⟪z,T a⟫_ℂ = ⟪y,a.val⟫_ℂ) w
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a
    rw [ht]
    exact he a
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪z,T (S.orthogonalProjection x)⟫_ℂ = _
  rw [hh]
  have h := S.starProjection_inner_eq_zero x y ((LinearMap.range e).le_topologicalClosure hy)
  rw [inner_sub_left,sub_eq_zero] at h
  exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) h.symm).trans (inner_conj_symm _ _))
end
end Entropy
