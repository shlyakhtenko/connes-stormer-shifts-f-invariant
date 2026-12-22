import Entropy.Matrix.PolarFixed
import Entropy.Matrix.RealCommute
import Entropy.Matrix.SignApproximation
import Entropy.Matrix.LeastVector

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

theorem tomita_sign [Nontrivial H] (b : H →L[ℂ] H) (hb : b ∈ M.commutant) (hn : ‖b‖ ≤ 1)
    (y : H →L[ℂ] H) (hy : y ∈ M) (hs : IsSelfAdjoint y) :
    ∃ s ∈ M, IsSelfAdjoint s ∧ ‖s‖ ≤ 1 ∧
      ∀ r : ℂ, r.re = 1 → ⟪b ξ,y ξ⟫_ℝ ≤ ⟪r • s ξ,y ξ⟫_ℝ := by
  obtain ⟨p,hp,hπ,he⟩ := sign_cut M y hy hs
  let s := 1 - (p+p)
  have hu : IsSelfAdjoint s := (show IsSelfAdjoint (1 : H →L[ℂ] H) from star_one _).sub
    (hπ.isSelfAdjoint.add hπ.isSelfAdjoint)
  have hm : s ∈ M := M.toStarSubalgebra.sub_mem M.one_mem (M.toStarSubalgebra.add_mem hp hp)
  have h1 : s * s = 1 := by
    have hpp : p * p = p := hπ.isIdempotentElem
    simp only [s,sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,hpp]
    abel
  have hunit : s ∈ unitary (H →L[ℂ] H) := ⟨by rw [hu.star_eq,h1],by rw [hu.star_eq,h1]⟩
  have hsn := CStarRing.norm_of_mem_unitary hunit
  change s * CFC.abs y = y at he
  have he' : s * y = CFC.abs y := by rw [← he,← mul_assoc,h1,one_mul,he]
  have hmem : CFC.abs y ∈ M := he' ▸ M.mul_mem hm hy
  have hcomm : Commute s (CFC.abs y) := by
    have ht := congrArg star he
    rw [star_mul,hu.star_eq,hs.star_eq,(IsSelfAdjoint.of_nonneg (CFC.abs_nonneg y)).star_eq] at ht
    exact he.trans ht.symm
  let A := CFC.sqrt (CFC.abs y)
  have hc (u : H →L[ℂ] H) (h : Commute u (CFC.abs y)) : Commute A u := by
    unfold A
    rw [CFC.sqrt_eq_cfc]
    exact h.symm.cfc_nnreal _
  have hsA := (hc s hcomm).eq
  have hbA := (hc b (show Commute (CFC.abs y) b from mem_commutant_iff.mp hb _ hmem).symm).eq
  have hA : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hf (u : H →L[ℂ] H) (h : A*u = u*A) :
      ⟪u ξ,y ξ⟫_ℂ = ⟪u (A ξ),s (A ξ)⟫_ℂ := by
    have ht : A * (s * A) = y := by
      rw [← mul_assoc,hsA,mul_assoc]
      exact (congrArg (s * ·) (CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg y))).trans he
    conv_lhs => rhs; rw [← ht]
    rw [ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,hA.star_eq,← ContinuousLinearMap.mul_apply,h]
    rfl
  refine ⟨s,hm,hu,hsn.le,?_⟩
  intro r hr
  have hu' : ⟪s (A ξ),s (A ξ)⟫_ℂ = ⟪A ξ,A ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right s,← ContinuousLinearMap.star_eq_adjoint,
      hu.star_eq,← ContinuousLinearMap.mul_apply,h1,ContinuousLinearMap.one_apply]
  rw [inner_real_eq_re_inner,inner_real_eq_re_inner,inner_smul_left,hf b hbA,hf s hsA,
    hu',inner_self_eq_norm_sq_to_K]
  change _ ≤ ((starRingEnd ℂ) r * (‖A ξ‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.conj_re,hr,one_mul,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  have hbound (u : H →L[ℂ] H) (h : ‖u‖ ≤ 1) : ‖u (A ξ)‖ ≤ ‖A ξ‖ :=
    (u.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
    rw [sq]
    exact mul_le_mul (hbound b hn) (hbound s hsn.le) (norm_nonneg _) (norm_nonneg _)))

end
end Entropy
