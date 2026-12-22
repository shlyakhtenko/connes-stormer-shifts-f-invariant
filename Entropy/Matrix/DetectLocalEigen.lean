import Entropy.Matrix.ModularEigen
namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (q : I → ℝ)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)

theorem detect_local_eigen (hd : Dense (⋃ A, Set.range (j A)))
    (hg : DenseRange (fun a => π a ξ))
    (he : ∀ A i k, stateEigen (normalClosure π) ξ ((blockWeight q i / blockWeight q k)^2)
      (π (j A (single i k 1))))
    {t : ℝ} {x : H →L[ℂ] H} (hx : stateEigen (normalClosure π) ξ t x) (hn : x ξ ≠ 0) :
    ∃ A : Finset G, ∃ i k : Config A I, t = (blockWeight q i / blockWeight q k)^2 ∧
      π (j A (single i k 1)) ξ ≠ 0 := by
  by_contra! h
  have hz (y : T) : ⟪π y ξ,x ξ⟫_ℂ = 0 := by
    refine hd.denseRange_val.induction_on (p := fun a => ⟪π a ξ,x ξ⟫_ℂ = 0)
      y (isClosed_eq (by fun_prop) continuous_const) ?_
    rintro ⟨a,ha⟩
    obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp ha
    change ⟪π (j A X) ξ,x ξ⟫_ℂ = 0
    clear ha
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X Y hX hY => simp [hX,hY]
    | h_std_basis i k z =>
      let u := π (j A (single i k 1))
      by_cases hzero : u ξ = 0
      · rw [show single i k z = z • single i k (1 : ℂ) by rw [Matrix.smul_single,smul_eq_mul,mul_one],
          map_smul,map_smul,ContinuousLinearMap.smul_apply]
        change ⟪z • u ξ,x ξ⟫_ℂ = 0
        rw [hzero,smul_zero,inner_zero_left]
      have hu := he A i k
      have h₁ := hx.2 (star u) ((normalClosure π).toStarSubalgebra.star_mem' hu.1)
      have h₂ := eigen_adjoint _ ξ hu x hx.1
      have hdif : (t:ℂ) ≠ (((blockWeight q i / blockWeight q k)^2 : ℝ) : ℂ) :=
        Complex.ofReal_injective.ne (fun e => hzero (h A i k e))
      have ha : vecForm ξ (star u*x) = 0 :=
        (mul_eq_zero.mp (show ((t:ℂ) - (((blockWeight q i / blockWeight q k)^2 : ℝ) : ℂ)) *
          vecForm ξ (star u*x) = 0 by
            rw [sub_mul,sub_eq_zero]; exact h₁.symm.trans h₂)).resolve_left (sub_ne_zero.mpr hdif)
      change ⟪ξ,star u (x ξ)⟫_ℂ = 0 at ha
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at ha
      rw [show single i k z = z • single i k (1 : ℂ) by rw [Matrix.smul_single,smul_eq_mul,mul_one],
        map_smul,map_smul,ContinuousLinearMap.smul_apply,inner_smul_left]
      exact mul_eq_zero_of_right _ ha
  exact hn (inner_self_eq_zero.mp (hg.induction_on (p := fun a => ⟪a,x ξ⟫_ℂ = 0)
    (x ξ) (isClosed_eq (by fun_prop) continuous_const) hz))

end
end Entropy
