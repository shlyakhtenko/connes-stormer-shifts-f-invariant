import Entropy.Matrix.EigenApprox

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

variable (J : H →ₗ⋆[ℂ] H)
  (hi : ∀ x, J (J x) = x) (ha : ∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ)
  (he : ∀ (a : H →L[ℂ] H) (c : ℝ), 0 < c → stateEigen M ξ (c^2) a →
    J (a ξ) = (c : ℂ)⁻¹ • star a ξ)
  (hd : Dense (Submodule.span ℂ (eigenVectors M ξ) : Set H))

include hi ha he hd in
theorem eigen_right {x b : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hx : stateEigen M ξ (c^2) x) (hb : b ∈ M) :
    J (x (J (b ξ))) = (c : ℂ)⁻¹ • b (star x ξ) := by
  apply eigen_ext M ξ hd
  intro y d hdp hy
  have hxy : stateEigen M ξ ((d*c)^2) (y*x) := by
    rw [mul_pow]; exact eigen_multiply M ξ hy hx
  have hv := he (y*x) _ (mul_pos hdp hc) hxy
  have hne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hnd : (d : ℂ) ≠ 0 := by exact_mod_cast hdp.ne'
  have hk : star x (J (y ξ)) = (c : ℂ) • J ((y*x) ξ) := by
    rw [hv,star_mul,he y d hdp hy,map_smul,Complex.ofReal_mul,smul_smul,
      mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hne,one_mul]
    rfl
  have h := ha (J (y ξ)) (x (J (b ξ)))
  rw [hi,← ContinuousLinearMap.adjoint_inner_right x,← ContinuousLinearMap.star_eq_adjoint] at h
  have ht := eigen_adjoint M ξ hx (star y * b)
    (M.mul_mem (M.toStarSubalgebra.star_mem' hy.1) hb)
  have h₁ : ⟪y ξ,b (star x ξ)⟫_ℂ = (c : ℂ)^2 * ⟪(y*x) ξ,b ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.adjoint_inner_right (y*x),← ContinuousLinearMap.star_eq_adjoint,
      star_mul,← Complex.ofReal_pow]
    exact ht
  rw [h,hk,inner_smul_right,ha,inner_smul_right,h₁]
  field_simp

include hi ha he hd in
theorem eigen_pair_mem {b : H →L[ℂ] H} (hb : b ∈ M) :
    graphPair (b ξ) (J (star b ξ)) ∈ (Submodule.span ℂ (eigenPairs M ξ)).topologicalClosure := by
  apply eigen_approx M ξ hd
  intro x c hc hx
  have h := ha (J (x ξ)) (star b ξ)
  rw [hi,he x c hc hx,inner_smul_right] at h
  have ht : ⟪star b ξ,star x ξ⟫_ℂ = (c : ℂ)^2 * ⟪x ξ,b ξ⟫_ℂ := by
    have e := eigen_adjoint M ξ hx b hb
    change ⟪ξ,b (star x ξ)⟫_ℂ = _ * ⟪ξ,star x (b ξ)⟫_ℂ at e
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint,Complex.ofReal_pow] at e
    exact e
  simp only [graphPair,PiLp.add_apply,slot_apply,ite_true,Bool.false_eq_true,Bool.true_eq_false,
    ite_false,zero_add,add_zero,h,ht]
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

include hd in
theorem eigen_cyclic : DenseRange (fun a : M.toStarSubalgebra => a.val ξ) := by
  let f : M.toStarSubalgebra →ₗ[ℂ] H :=
    { toFun := fun a => a.val ξ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : Submodule.span ℂ (eigenVectors M ξ) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,_,_,he,rfl⟩
    exact ⟨⟨e,he.1⟩,rfl⟩
  exact Dense.mono (show (Submodule.span ℂ (eigenVectors M ξ) : Set H) ⊆ Set.range f from h) hd

include hi ha he hd in
theorem eigen_commute {x a : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hx : stateEigen M ξ (c^2) x) (ha' : a ∈ M) (v : H) :
    a (J (x (J v))) = J (x (J (a v))) := by
  have hJ := anti_continuous J ha
  refine (eigen_cyclic M ξ hd).induction_on (p := fun z =>
    a (J (x (J z))) = J (x (J (a z)))) v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  change a (J (x (J (b.val ξ)))) = J (x (J ((a*b.val) ξ)))
  rw [eigen_right M ξ J hi ha he hd hc hx b.property,
    eigen_right M ξ J hi ha he hd hc hx (M.mul_mem ha' b.property),map_smul]
  rfl

end
end Entropy
