import Entropy.Tree.JointKernel
import Mathlib.Data.Finset.NoncommProd

namespace Entropy
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section
variable {G H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (Q : G → H →L[ℂ] H) (hc : ∀ a b, Commute (Q a) (Q b))

def projFamilyProd (A : Finset G) : H →L[ℂ] H :=
  A.noncommProd Q (fun a _ b _ _ => hc a b)

theorem projFamilyProd_empty : projFamilyProd Q hc ∅ = 1 := by
  simp [projFamilyProd]

theorem projFamilyProd_insert [DecidableEq G] (a : G) (A : Finset G) (h : a ∉ A) :
    projFamilyProd Q hc (insert a A) = Q a * projFamilyProd Q hc A :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ h

theorem projFamilyProd_right [DecidableEq G] (a : G) (A : Finset G) (h : a ∉ A) :
    projFamilyProd Q hc (insert a A) = projFamilyProd Q hc A * Q a :=
  Finset.noncommProd_insert_of_notMem' _ _ _ _ h

theorem projection_law [Countable G] (ξ : H) (hx : ‖ξ‖ = 1)
    (hs : ∀ a v w, ⟪Q a v,w⟫_ℂ = ⟪v,Q a w⟫_ℂ)
    (hi : ∀ a v, Q a (Q a v) = Q a v) :
    ∃ μ : Measure (Set G), IsProbabilityMeasure μ ∧ ∀ A, μ (inclusionEvent A) =
      ENNReal.ofReal (‖projFamilyProd Q hc A ξ‖ ^ 2) := by
  classical
  apply spectral_joint_law Q _ (projFamilyProd_empty Q hc) _ _ _ ξ hx
  · intro a A ha v
    rw [projFamilyProd_right Q hc a A ha]
    rfl
  · intro a A ha v
    exact DFunLike.congr_fun ((projFamilyProd_right Q hc a A ha).symm.trans
      (projFamilyProd_insert Q hc a A ha)) v
  intro a v
  rw [hs,map_sub,hi,sub_self,inner_zero_right]

variable [MeasurableSpace I] [MeasurableSpace H] [BorelSpace H]

theorem projection_kernel [Countable G] (ρ : Measure I)
    (D : I → G → H →L[ℂ] H) (hd : ∀ i a b, Commute (D i a) (D i b))
    (hm : ∀ a (v : I → H), Measurable v → Measurable (fun i => D i a (v i)))
    (ξ : H) (hx : ‖ξ‖ = 1)
    (hs : ∀ᵐ i ∂ρ, ∀ a v w, ⟪D i a v,w⟫_ℂ = ⟪v,D i a w⟫_ℂ)
    (hi : ∀ᵐ i ∂ρ, ∀ a v, D i a (D i a v) = D i a v) :
    ∃ κ : Kernel I (Set G), IsMarkovKernel κ ∧ ∀ᵐ i ∂ρ, ∀ A, κ i (inclusionEvent A) =
      ENNReal.ofReal (‖projFamilyProd (D i) (hd i) A ξ‖ ^ 2) := by
  classical
  apply inclusion_kernel ρ (fun A i => ENNReal.ofReal (‖projFamilyProd (D i) (hd i) A ξ‖ ^ 2))
  · intro A
    have h : Measurable (fun i => projFamilyProd (D i) (hd i) A ξ) := by
      induction A using Finset.induction_on with
      | empty => simp [projFamilyProd_empty]
      | @insert a A ha ih =>
        simp only [projFamilyProd_insert _ _ _ _ ha,ContinuousLinearMap.mul_apply]
        exact hm a _ ih
    exact (h.norm.pow_const 2).ennreal_ofReal
  filter_upwards [hs,hi] with i hsi hii
  exact projection_law (D i) (hd i) ξ hx hsi hii

end
end Entropy
