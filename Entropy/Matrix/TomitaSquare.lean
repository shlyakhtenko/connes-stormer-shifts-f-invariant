import Entropy.Matrix.BoundedTomita

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

theorem difference_inner (x y : H) :
    ⟪tomitaDifference S x,y⟫_ℂ = ⟪tomitaDifference S y,x⟫_ℂ := by
  have h (v : H) : (⟪tomitaDifference S v,y⟫_ℂ).re =
      (⟪tomitaDifference S y,v⟫_ℂ).re :=
    (tomita_difference_symmetric S v y).trans (real_inner_comm _ _)
  apply Complex.ext (h x)
  have hh := h (I • x)
  simpa [tomita_difference_I,inner_smul_left,inner_smul_right] using hh

theorem difference_dense : DenseRange (tomitaDifference S) := by
  intro x
  change x ∈ (tomitaDifference S).range.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro y hy
  have hz : tomitaDifference S y = 0 := by
    apply ext_inner_left ℝ
    intro w
    rw [inner_zero_right,← tomita_difference_symmetric]
    exact (Submodule.mem_orthogonal _ _).mp hy _ ⟨w,rfl⟩
  have he := tomita_difference_injective S (hz.trans (map_zero _).symm)
  rw [he,inner_zero_right]

def tomitaSquare : H →L[ℂ] H where
  toFun x := tomitaDifference S (tomitaDifference S x)
  map_add' := by intros; simp
  map_smul' c x := by
    have h : c • x = c.re • x + c.im • (I • x) := by
      rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,re_add_im]
    rw [h,map_add,map_add,map_smul,map_smul,map_smul,map_smul,tomita_difference_I,
      neg_smul,map_neg,tomita_difference_I,neg_smul,neg_neg,
      ← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,re_add_im]
    rfl
  cont := by fun_prop

theorem tomita_square_nonneg : 0 ≤ tomitaSquare S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  constructor
  · intro x y
    change ⟪tomitaDifference S (tomitaDifference S x),y⟫_ℂ =
      ⟪x,tomitaDifference S (tomitaDifference S y)⟫_ℂ
    rw [difference_inner S (tomitaDifference S x) y]
    apply (starRingEnd ℂ).injective
    rw [inner_conj_symm,inner_conj_symm,difference_inner S (tomitaDifference S y) x]
  intro x
  change 0 ≤ ⟪tomitaDifference S (tomitaDifference S x),x⟫_ℝ
  rw [tomita_difference_symmetric]
  exact real_inner_self_nonneg

end
end Entropy
