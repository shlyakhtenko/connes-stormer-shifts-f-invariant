import Entropy.Matrix.RepresentedEntry
import Entropy.Matrix.WeightedIntegral

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


variable [Nonempty I] (v : H) (hv : ‖v‖ = 1)

include hv in
theorem independent_scalar (X : VonNeumannAlgebra H) :
    independentSites v X ⊥ := by
  intro x _ y hy
  have he : ∃ c : ℂ, y = c • (1 : H →L[ℂ] H) := by
    let ι : Matrix Unit Unit ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) := {
      toFun := fun Z => algebraMap ℂ (H →L[ℂ] H) (Z () ())
      map_zero' := by simp
      map_one' := by simp
      map_add' := by intros; simp
      map_mul' := by intros; simp [Matrix.mul_apply]
      commutes' := by intro c; simp [Algebra.algebraMap_eq_smul_one]
      map_star' := by intro Z; simp [Algebra.algebraMap_eq_smul_one] }
    obtain ⟨Z,rfl⟩ := (finite_representation_closed (M := fullMatrix Unit) ι y).mp
      ((show (⊥ : VonNeumannAlgebra H) ≤ normalClosure (M := fullMatrix Unit) ι from bot_le) hy)
    exact ⟨Z () (),by simp [ι,Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨c,rfl⟩ := he
  rw [mul_smul_comm,mul_one,map_smul,map_smul,vecForm_one v hv,smul_eq_mul,smul_eq_mul,
    mul_one,mul_comm]

include hf hv in
theorem matrix_divergence :
    siteDivergence f v A = Real.log (Fintype.card I) - vonEntropy (vectorDensity f v hv) := by
  have h := (conditional_upper_iff f hf v hv
    (vn_commute_flip (show (⊥ : VonNeumannAlgebra H) ≤ A.commutant from bot_le))).2.mpr
    (independent_scalar v hv A)
  rw [traceConditional,sup_bot_eq] at h
  linarith

omit [Nonempty I] in
theorem diagonal_functional (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
    (q : I → ℝ) (hp : ∀ i j, ψ (siteUnit f i j) = if i = j then (q i : ℂ) else 0)
    (X : Matrix I I ℂ) : ψ (f X) = ∑ i, (q i : ℂ) * X i i := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => simp only [map_add,hx,hy,Matrix.add_apply,mul_add,sum_add_distrib]
  | h_std_basis i j c =>
    have he : single i j c = c • single i j (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    conv_lhs => rw [he,map_smul,map_smul,smul_eq_mul]
    change c * ψ (siteUnit f i j) = _
    rw [hp]
    by_cases hij : i = j
    · subst j; simp [single_apply,mul_comm]
    · simp [single_apply,hij,Ne.symm hij,ite_and]

include hf hv in
theorem matrix_reference (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (q : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < siteMass f v i → 0 < q i)
    (hp : ∀ i j, ψ (siteUnit f i j) = if i = j then (q i : ℂ) else 0) :
    relativeIntegral v A ψ = siteDivergence f v A - Real.log (Fintype.card I) -
      ∑ i, siteMass f v i * Real.log (q i) := by
  refine weighted_integral f v A ψ q hq (fun i => unit_mem_factor f hf i i) ?_ hv hs
  intro x hx
  obtain ⟨X,rfl⟩ := (hf _).mp hx
  rw [← map_star,← map_mul,diagonal_functional f ψ q hp,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [matrix_row_energy f v hv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

end
end Entropy
