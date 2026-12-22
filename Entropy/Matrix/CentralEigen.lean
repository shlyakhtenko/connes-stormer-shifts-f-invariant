import Entropy.Matrix.StateCentralizer
import Entropy.Matrix.PartitionUpper

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open scoped ComplexConjugate
variable (N : VonNeumannAlgebra H) (v : H) {t : ℝ} {x : H →L[ℂ] H}

def stateEigen (t : ℝ) (x : H →L[ℂ] H) :=
  x ∈ N ∧ ∀ y ∈ N, vecForm v (x*y) = (t : ℂ) * vecForm v (y*x)

theorem eigen_adjoint (hx : stateEigen N v t x) (y : H →L[ℂ] H) (hy : y ∈ N) :
    vecForm v (y * star x) = (t : ℂ) * vecForm v (star x * y) := by
  have h (z : H →L[ℂ] H) : conj (vecForm v z) = vecForm v (star z) := by
    change conj ⟪v,z v⟫_ℂ = ⟪v,star z v⟫_ℂ
    rw [inner_conj_symm,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have he := congrArg (starRingEnd ℂ) (hx.2 (star y) (N.toStarSubalgebra.star_mem' hy))
  rwa [map_mul (starRingEnd ℂ),h,h,star_mul,star_mul,star_star,Complex.conj_ofReal] at he

theorem eigen_products (ht : t ≠ 0) (hx : stateEigen N v t x) :
    star x * x ∈ stateCentralizer N v ∧ x * star x ∈ stateCentralizer N v := by
  have ha := N.toStarSubalgebra.star_mem' hx.1
  constructor
  · apply (stateCentralizer_iff N v _).mpr
    refine ⟨N.mul_mem ha hx.1,fun y hy => ?_⟩
    change vecForm v (star x * x * y) = vecForm v (y * (star x * x))
    apply mul_left_cancel₀ (show (t : ℂ) ≠ 0 by exact_mod_cast ht)
    rw [mul_assoc,← mul_assoc y,← eigen_adjoint N v hx _ (N.mul_mem hx.1 hy),
      ← hx.2 _ (N.mul_mem hy ha),mul_assoc]
  · apply (stateCentralizer_iff N v _).mpr
    refine ⟨N.mul_mem hx.1 ha,fun y hy => ?_⟩
    change vecForm v (x * star x * y) = vecForm v (y * (x * star x))
    rw [mul_assoc,← mul_assoc y,hx.2 _ (N.mul_mem ha hy),
      eigen_adjoint N v hx _ (N.mul_mem hy hx.1),mul_assoc]

theorem normal_of_commuting_products (ha : Commute (star x * x) x)
    (hb : Commute (x * star x) x) : x * star x = star x * x := by
  let a := star x * x
  let b := x * star x
  have h₁ : a*b = b*b := by
    calc
      a*b = a*x*star x := (mul_assoc _ _ _).symm
      _ = (x*a)*star x := by rw [ha.eq]
      _ = b*b := by unfold a b; simp only [mul_assoc]
  have h₂ : a*b = a*a := by
    calc
      a*b = star x*(x*b) := mul_assoc _ _ _
      _ = star x*(b*x) := by rw [hb.eq]
      _ = a*a := by unfold a b; simp only [mul_assoc]
  have hsa : star a = a := by simp [a]
  have hsb : star b = b := by simp [b]
  have h₃ := congrArg star h₂
  simp only [star_mul,hsa,hsb] at h₃
  apply sub_eq_zero.mp
  apply (CStarRing.star_mul_self_eq_zero_iff (b-a)).mp
  rw [star_sub,hsa,hsb,sub_mul,mul_sub,mul_sub,← h₁,h₂,h₃,sub_self]

theorem eigen_vanish (ht : t ≠ 1) (hx : stateEigen N v t x) (hn : x * star x = star x * x) :
    x v = 0 := by
  have he := hx.2 (star x) (N.toStarSubalgebra.star_mem' hx.1)
  rw [hn] at he
  have hz := (sub_eq_zero.mpr he)
  rw [← one_sub_mul] at hz
  have h := (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (Ne.symm (show (t : ℂ) ≠ 1 by exact_mod_cast ht)))
  change ⟪v,star x (x v)⟫_ℂ = 0 at h
  rwa [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_zero] at h

end
end Entropy
