import Entropy.Matrix.AmbientMASA
import Entropy.Matrix.ProductModular

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Matrix
variable {N : VonNeumannAlgebra H} (m : ModularModel (vnData N) H)
  (ha : ∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x)

include ha in
theorem modular_eigen (x : H →L[ℂ] H) (hx : x ∈ N) (c : ℝ)
    (he : m.J (star x m.ξ) = (c : ℂ) • x m.ξ) :
    stateEigen N m.ξ (c^2) x := by
  have hf : star x m.ξ = (c : ℂ) • m.J (x m.ξ) := by
    have h := congrArg m.J he
    simpa only [m.invol,map_smulₛₗ,Complex.conj_ofReal] using h
  refine ⟨hx,fun y hy => ?_⟩
  have hcom := m.commute ⟨y,hy⟩ ⟨star x,N.toStarSubalgebra.star_mem' hx⟩ m.ξ
  rw [m.fixed] at hcom
  erw [ha,ha,ha,ha] at hcom
  change y (m.J (star x m.ξ)) = m.J (star x (m.J (y m.ξ))) at hcom
  have h₁ : ⟪m.J (x m.ξ),y m.ξ⟫_ℂ = (c : ℂ) * ⟪m.ξ,y (x m.ξ)⟫_ℂ := by
    have h := congrArg (fun z => ⟪m.ξ,z⟫_ℂ) hcom
    dsimp only at h
    rw [he,map_smul,inner_smul_right,conjugation_inner, m.fixed,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at h
    have hi := m.anti (x m.ξ) (m.J (y m.ξ))
    rw [m.invol] at hi
    exact hi.trans h.symm
  change ⟪m.ξ,x (y m.ξ)⟫_ℂ = _ * ⟪m.ξ,y (x m.ξ)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    hf,inner_smul_left,Complex.conj_ofReal,h₁,Complex.ofReal_pow,pow_two,mul_assoc]

variable {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
  {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
  (q : I → ℝ) (hq : ∀ i, q i ≠ 0)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (s : ModularModel (vnData (normalClosure π)) H)
  (hs : ∀ (a : (normalClosure π).toStarSubalgebra) x, s.act a x = a.val x)
  (he : ∀ A X, s.J (π (j A X) s.ξ) = π (j A (weightedStar (blockWeight q) X)) s.ξ)

include hs he in
theorem word_eigen (A : Finset G) (i k : Config A I) :
    stateEigen (normalClosure π) s.ξ ((blockWeight q i / blockWeight q k)^2)
      (π (j A (single i k 1))) := by
  apply modular_eigen s hs (π (j A (single i k 1))) (normalInclusion π _).property
  rw [← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one,
    he,weightedStar_single,map_one,mul_one,map_smul,map_smul,ContinuousLinearMap.smul_apply,
    Complex.ofReal_div]

include hs he hq in
theorem spectral_test (hd : Dense (⋃ A, Set.range (j A)))
    (a : H →L[ℂ] H) (ha' : a ∈ normalClosure π)
    (ht : ∀ (t : ℝ), t ≠ 0 → ∀ x, stateEigen (normalClosure π) s.ξ t x →
      vecForm s.ξ (a*x) = vecForm s.ξ (x*a)) :
    a ∈ stateCentralizer (normalClosure π) s.ξ := by
  apply (centralizer_local_test s.ξ π a ha').mpr
  intro x
  refine hd.denseRange_val.induction_on (p := fun x => ⟪s.ξ,a (π x s.ξ)⟫_ℂ = ⟪s.ξ,π x (a s.ξ)⟫_ℂ)
    x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨y,hy⟩
  obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hy
  change ⟪s.ξ,a (π (j A X) s.ξ)⟫_ℂ = ⟪s.ξ,π (j A X) (a s.ξ)⟫_ℂ
  clear hy
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => simp [hX,hY]
  | h_std_basis i k z =>
    have h := ht _ (pow_ne_zero 2 (div_ne_zero (blockWeight_ne q hq i)
      (blockWeight_ne q hq k))) _ (word_eigen π q j s hs he A i k)
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      map_smul,inner_smul_right,inner_smul_right]
    exact congrArg (fun c => z*c) h

end
end Entropy
