import Entropy.Matrix.EigenBound
import Entropy.Matrix.ModularEigen
namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (q : I → ℝ)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)


theorem eigen_orthogonal (M : VonNeumannAlgebra H) {s t : ℝ} {u x : H →L[ℂ] H}
    (hu : stateEigen M ξ s u) (hx : stateEigen M ξ t x) (h : t ≠ s) :
    ⟪u ξ,x ξ⟫_ℂ = 0 := by
  have h₁ := hx.2 (star u) (M.toStarSubalgebra.star_mem' hu.1)
  have h₂ := eigen_adjoint _ ξ hu x hx.1
  have hd : (t:ℂ) ≠ (s:ℂ) := Complex.ofReal_injective.ne h
  have ha : vecForm ξ (star u*x) = 0 :=
    (mul_eq_zero.mp (show ((t:ℂ) - (s:ℂ))*vecForm ξ (star u*x) = 0 by
      rw [sub_mul,sub_eq_zero]; exact h₁.symm.trans h₂)).resolve_left (sub_ne_zero.mpr hd)
  change ⟪ξ,star u (x ξ)⟫_ℂ = 0 at ha
  rwa [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at ha

variable (he : ∀ A i k, stateEigen (normalClosure π) ξ ((blockWeight q i / blockWeight q k)^2)
      (π (j A (single i k 1))))
include he in
theorem local_eigen_part (A : Finset G) (X : Matrix (Config A I) (Config A I) ℂ) (t : ℝ) :
    ∃ Y : Matrix (Config A I) (Config A I) ℂ, stateEigen (normalClosure π) ξ t (π (j A Y)) ∧
      ∀ x, stateEigen (normalClosure π) ξ t x → ⟪π (j A X) ξ - π (j A Y) ξ,x ξ⟫_ℂ = 0 := by
  let S := homogeneousSpace (normalClosure π) ξ t
  induction X using Matrix.induction_on' with
  | h_zero =>
    refine ⟨0,by rw [map_zero,map_zero]; exact S.zero_mem,by intros; simp⟩
  | h_add X Y hX hY =>
    obtain ⟨U,hu,h⟩ := hX
    obtain ⟨V,hv,k⟩ := hY
    refine ⟨U+V,by rw [map_add,map_add]; exact S.add_mem hu hv,?_⟩
    intro x hx
    simp only [map_add,ContinuousLinearMap.add_apply,add_sub_add_comm,inner_add_left,h x hx,k x hx,add_zero]
  | h_std_basis i k z =>
    have e : π (j A (single i k z)) = z • π (j A (single i k 1)) := by
      rw [show single i k z = z • single i k (1 : ℂ) by rw [Matrix.smul_single,smul_eq_mul,mul_one],
        map_smul,map_smul]
    by_cases h : t = (blockWeight q i / blockWeight q k)^2
    · refine ⟨single i k z,?_,by intros; simp⟩
      rw [e]
      exact S.smul_mem z (show stateEigen (normalClosure π) ξ t _ by rw [h]; exact he A i k)
    · refine ⟨0,by rw [map_zero,map_zero]; exact S.zero_mem,?_⟩
      intro x hx
      rw [e,map_zero,map_zero,ContinuousLinearMap.zero_apply,sub_zero,ContinuousLinearMap.smul_apply,
        inner_smul_left,eigen_orthogonal ξ _ (he A i k) hx h,mul_zero]

include he in
theorem local_eigen_dense (hd : Dense (⋃ A, Set.range (j A)))
    (hg : DenseRange (fun a => π a ξ))
    {t : ℝ} {x : H →L[ℂ] H} (hx : stateEigen (normalClosure π) ξ t x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset G, ∃ Y : Matrix (Config A I) (Config A I) ℂ,
      stateEigen (normalClosure π) ξ t (π (j A Y)) ∧ ‖(x - π (j A Y)) ξ‖ < ε := by
  have hd' := hg.comp hd.denseRange_val (by fun_prop)
  obtain ⟨_,h,⟨⟨b,hb⟩,rfl⟩⟩ := Metric.dense_iff.mp hd' (x ξ) ε hε
  change dist (π b ξ) (x ξ) < ε at h
  obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hb
  obtain ⟨Y,hy,ho⟩ := local_eigen_part π ξ q j he A X t
  refine ⟨A,Y,hy,?_⟩
  have hs : stateEigen (normalClosure π) ξ t (x - π (j A Y)) :=
    (homogeneousSpace (normalClosure π) ξ t).sub_mem hx hy
  have e := ho _ hs
  have e' := inner_neg_right (𝕜 := ℂ) (π (j A X) ξ - π (j A Y) ξ) ((x - π (j A Y)) ξ)
  rw [e,neg_zero,ContinuousLinearMap.sub_apply,neg_sub] at e'
  rw [ContinuousLinearMap.sub_apply]
  have k := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e'
  rw [sub_add_sub_cancel, norm_sub_rev (π (j A Y) ξ) (x ξ)] at k
  rw [dist_eq_norm] at h
  nlinarith [sq_nonneg ‖π (j A X) ξ - π (j A Y) ξ‖,norm_nonneg (π (j A X) ξ - x ξ)]

end
end Entropy
