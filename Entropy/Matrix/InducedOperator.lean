import Entropy.Matrix.CoupledActions
import Entropy.Matrix.NormalAction
import Mathlib.Analysis.Normed.Operator.Extend

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (N : VonNeumannAlgebra H) (W : I → H →L[ℂ] K)

def inducedSum (a : N.toStarSubalgebra) : (I × H →₀ ℂ) →ₗ[ℂ] K :=
  Finsupp.linearCombination ℂ fun z => W z.1 (a.val z.2)

variable (hc : ∀ i j, (W i).adjoint.comp (W j) ∈ N.commutant)
  (hd : DenseRange (inducedSum N W 1))

include hc in
theorem induced_pair (a : N.toStarSubalgebra) (i j : I) (x y : H) :
    ⟪W i (a.val x),W j y⟫_ℂ = ⟪W i x,W j (star a.val y)⟫_ℂ := by
  have h := mem_commutant_iff.mp (hc i j) (star a.val) (N.toStarSubalgebra.star_mem' a.property)
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right (W i) x,
    ← ContinuousLinearMap.adjoint_inner_right a.val,← ContinuousLinearMap.star_eq_adjoint]
  exact congrArg (fun z : H →L[ℂ] H => ⟪x,z y⟫_ℂ) h

include hc in
theorem induced_bound (a : N.toStarSubalgebra) (r : I × H →₀ ℂ) :
    ‖inducedSum N W a r‖ ≤ ‖a‖ * ‖inducedSum N W 1 r‖ := by
  obtain ⟨b,hb⟩ : ∃ b : N.toStarSubalgebra, star a * a + star b * b = ((‖a‖ : ℂ)^2) • (1 : N.toStarSubalgebra) := square_complement (A := vnData N) a
  have he (i j : I) (x y : H) :
      ⟪W i (a.val x),W j (a.val y)⟫_ℂ + ⟪W i (b.val x),W j (b.val y)⟫_ℂ =
        (‖a‖ : ℂ)^2 * ⟪W i x,W j y⟫_ℂ := by
    rw [induced_pair N W hc a,induced_pair N W hc b,← inner_add_right,← map_add]
    change ⟪W i x,W j ((star a * a + star b * b : N.toStarSubalgebra).val y)⟫_ℂ = _
    rw [hb]
    change ⟪W i x,W j ((‖a‖ : ℂ)^2 • y)⟫_ℂ = _
    rw [map_smul,inner_smul_right]
  have hv : ⟪inducedSum N W a r,inducedSum N W a r⟫_ℂ +
      ⟪inducedSum N W b r,inducedSum N W b r⟫_ℂ =
      (‖a‖ : ℂ)^2 * ⟪inducedSum N W 1 r,inducedSum N W 1 r⟫_ℂ := by
    simp only [inducedSum,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← mul_add,← mul_add,he]
    change _ = (‖a‖ : ℂ)^2 * (r i * (star (r j) * ⟪W j.1 j.2,W i.1 i.2⟫_ℂ))
    rw [Complex.star_def]
    ring
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    ← Complex.ofReal_add,← Complex.ofReal_mul,Complex.ofReal_inj] at hv
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hv.le

def inducedOperator (a : N.toStarSubalgebra) := (inducedSum N W a).extendOfNorm (inducedSum N W 1)

include hc hd in
theorem induced_apply (a : N.toStarSubalgebra) (i : I) (x : H) :
    inducedOperator N W a (W i x) = W i (a.val x) := by
  have h := LinearMap.extendOfNorm_eq hd ⟨_,induced_bound N W hc a⟩ (Finsupp.single (i,x) 1)
  unfold inducedOperator
  simpa only [inducedSum,Finsupp.linearCombination_single,one_smul] using h

end
end Entropy
