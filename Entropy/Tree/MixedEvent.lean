import Entropy.Tree.ProjectionLaw

namespace Entropy
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (Q : G → H →L[ℂ] H) (hc : ∀ a b, Commute (Q a) (Q b))
  (hs : ∀ a v w, ⟪Q a v,w⟫_ℂ = ⟪v,Q a w⟫_ℂ)
  (hi : ∀ a v, Q a (Q a v) = Q a v)

include hc in
theorem complement_commute (a b : G) : Commute (1 - Q a) (1 - Q b) :=
  (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc a b))

def avoidanceProd := projFamilyProd (fun a => 1 - Q a) (complement_commute Q hc)

theorem avoidance_commute (a : G) (A : Finset G) :
    Commute (Q a) (avoidanceProd Q hc A) :=
  Finset.noncommProd_commute A (fun b => 1 - Q b) (fun x _ y _ _ => complement_commute Q hc x y) (Q a) fun b _ => (Commute.one_right _).sub_right (hc a b)

def mixedEvent (A B : Finset G) : Set (Set G) :=
  {S | (∀ x ∈ A, x ∉ S) ∧ ∀ y ∈ B, y ∈ S}

theorem mixed_measurable (A B : Finset G) : MeasurableSet (mixedEvent A B) := by
  have e : mixedEvent A B = (⋂ x : A, {S : Set G | x.val ∈ S}ᶜ) ∩ inclusionEvent B := by
    ext S
    simp [mixedEvent,inclusionEvent]
  rw [e]
  exact (MeasurableSet.iInter fun x => (measurableSet_mem _).compl).inter (inclusion_measurable B)

theorem projection_split_mass (T : H →L[ℂ] H) (v : H)
    (hs : ∀ u w, ⟪T u,w⟫_ℂ = ⟪u,T w⟫_ℂ) (hi : ∀ u, T (T u) = T u) :
    ENNReal.ofReal (‖v‖ ^ 2) =
      ENNReal.ofReal (‖T v‖ ^ 2) + ENNReal.ofReal (‖v - T v‖ ^ 2) := by
  have ho : ⟪T v,v - T v⟫_ℂ = 0 := by rw [hs,map_sub,hi,sub_self,inner_zero_right]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  simp only [sq]
  rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
    show T v + (v - T v) = v by abel]

include hs hi in
theorem mixed_probability (μ : Measure (Set G)) (ξ : H)
    (he : ∀ A, μ (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A ξ‖ ^ 2))
    (A B : Finset G) (hd : Disjoint A B) :
    μ (mixedEvent A B) =
      ENNReal.ofReal (‖avoidanceProd Q hc A (projFamilyProd Q hc B ξ)‖ ^ 2) := by
  classical
  induction A using Finset.induction_on generalizing B with
  | empty => simpa [mixedEvent,inclusionEvent,avoidanceProd,projFamilyProd_empty] using he B
  | @insert a A ha ih =>
    obtain ⟨hab,hd⟩ := Finset.disjoint_insert_left.mp hd
    have e : mixedEvent A B = mixedEvent A (insert a B) ∪ mixedEvent (insert a A) B := by
      ext S
      simp [mixedEvent]
      tauto
    have d : Disjoint (mixedEvent A (insert a B)) (mixedEvent (insert a A) B) := by
      apply Set.disjoint_left.mpr
      exact fun S h k => k.1 a (Finset.mem_insert_self _ _) (h.2 a (Finset.mem_insert_self _ _))
    have hm := measure_union d (mixed_measurable _ _) (μ := μ)
    rw [← e,ih B hd,ih _ (Finset.disjoint_insert_right.mpr ⟨ha,hd⟩),
      projFamilyProd_insert Q hc a B hab,ContinuousLinearMap.mul_apply,
      ← show Q a (avoidanceProd Q hc A (projFamilyProd Q hc B ξ)) =
        avoidanceProd Q hc A (Q a (projFamilyProd Q hc B ξ)) from
          DFunLike.congr_fun (avoidance_commute Q hc a A).eq _,
      projection_split_mass (Q a) _ (hs a) (hi a)] at hm
    have ep : avoidanceProd Q hc (insert a A) = (1 - Q a) * avoidanceProd Q hc A :=
      projFamilyProd_insert _ _ a A ha
    rw [ep,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hm.symm

end
end Entropy
