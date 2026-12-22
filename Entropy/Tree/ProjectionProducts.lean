import Entropy.Tree.ProjectionLaw

namespace Entropy
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (Q : G → H →L[ℂ] H) (hc : ∀ a b, Commute (Q a) (Q b))
  (hs : ∀ a v w, ⟪Q a v,w⟫_ℂ = ⟪v,Q a w⟫_ℂ)
  (hi : ∀ a v, Q a (Q a v) = Q a v)

include hs in
theorem product_symmetric (A : Finset G) (v w : H) :
    ⟪projFamilyProd Q hc A v,w⟫_ℂ = ⟪v,projFamilyProd Q hc A w⟫_ℂ := by
  classical
  induction A using Finset.induction_on generalizing v w with
  | empty => rw [projFamilyProd_empty]; rfl
  | @insert a A ha ih =>
    conv_lhs => rw [projFamilyProd_insert Q hc a A ha,ContinuousLinearMap.mul_apply,hs,ih]
    rw [projFamilyProd_right Q hc a A ha,ContinuousLinearMap.mul_apply]

include hi in
theorem product_fixed_at (A : Finset G) (v : H) (a : G) (ha : a ∈ A) :
    Q a (projFamilyProd Q hc A v) = projFamilyProd Q hc A v := by
  classical
  have e := projFamilyProd_insert Q hc a (A.erase a) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase ha] at e
  rw [e,ContinuousLinearMap.mul_apply,hi]

theorem product_fixes (A : Finset G) (v : H) (h : ∀ a ∈ A, Q a v = v) :
    projFamilyProd Q hc A v = v := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [projFamilyProd_empty]; rfl
  | @insert a A ha ih =>
    rw [projFamilyProd_insert Q hc a A ha,ContinuousLinearMap.mul_apply,
      ih (fun b hb => h b (Finset.mem_insert_of_mem hb)),h a (Finset.mem_insert_self _ _)]

include hi in
theorem product_decreasing {A B : Finset G} (h : A ⊆ B) (v : H) :
    projFamilyProd Q hc A (projFamilyProd Q hc B v) = projFamilyProd Q hc B v :=
  product_fixes Q hc A _ (fun a ha => product_fixed_at Q hc hi B v a (h ha))

theorem projection_norm_le (T : H →L[ℂ] H) (v : H)
    (hs : ∀ u w, ⟪T u,w⟫_ℂ = ⟪u,T w⟫_ℂ) (hi : ∀ u, T (T u) = T u) :
    ‖T v‖ ≤ ‖v‖ ∧ ‖v - T v‖ ≤ ‖v‖ := by
  have ho : ⟪T v,v - T v⟫_ℂ = 0 := by rw [hs,map_sub,hi,sub_self,inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [show T v + (v - T v) = v by abel] at h
  constructor <;> nlinarith [norm_nonneg v,sq_nonneg ‖v - T v‖,sq_nonneg ‖T v‖]

end
end Entropy
