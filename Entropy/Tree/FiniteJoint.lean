import Entropy.Tree.JointLaw
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Entropy
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Classical in
def putBit (a : G) (v : Bool) (b : G → Bool) : G → Bool := fun x => if x = a then v else b x

theorem putBit_measurable (a : G) (v : Bool) : Measurable (putBit a v) := by
  classical
  apply measurable_pi_lambda
  intro x
  by_cases h : x = a
  · simp [putBit,h]
  · simpa [putBit,h] using (show Measurable (fun b : G → Bool => b x) from measurable_pi_apply _)

theorem split_bits [DecidableEq G] (a : G) (μ ν : Measure (G → Bool)) (A : Finset G) (ha : a ∉ A) :
    let ρ := μ.map (putBit a true) + ν.map (putBit a false)
    ρ (bitsToSet ⁻¹' inclusionEvent A) =
      μ (bitsToSet ⁻¹' inclusionEvent A) + ν (bitsToSet ⁻¹' inclusionEvent A) ∧
    ρ (bitsToSet ⁻¹' inclusionEvent (insert a A)) = μ (bitsToSet ⁻¹' inclusionEvent A) := by
  classical
  have e (v : Bool) : putBit a v ⁻¹' (bitsToSet ⁻¹' inclusionEvent A) =
      bitsToSet ⁻¹' inclusionEvent A := by
    ext b
    simp only [Set.mem_preimage,inclusionEvent,bitsToSet,Set.mem_setOf_eq,putBit]
    exact forall_congr' fun x => forall_congr' fun hx =>
      by rw [if_neg (show x ≠ a from fun eq => ha (eq ▸ hx))]
  have d (v : Bool) : putBit a v ⁻¹' (bitsToSet ⁻¹' inclusionEvent (insert a A)) =
      {b | v = true ∧ b ∈ bitsToSet ⁻¹' inclusionEvent A} := by
    rw [← e v]
    ext b
    simp [bitsToSet,inclusionEvent,putBit]
  simp only [Measure.add_apply,Measure.map_apply (putBit_measurable _ _)
    (bits_measurable (inclusion_measurable _)),e,d]
  simp
  rfl

variable [DecidableEq G] (Q : G → H →L[ℂ] H) (P : Finset G → H →L[ℂ] H)
  (h₀ : P ∅ = 1) (hi : ∀ a A, a ∉ A → ∀ v, P (insert a A) v = P A (Q a v))
  (hc : ∀ a A, a ∉ A → ∀ v, P A (Q a v) = Q a (P A v))
  (ho : ∀ a v, ⟪Q a v,v - Q a v⟫_ℂ = 0)
include h₀ hi hc ho

theorem finite_joint_law (F : Finset G) (ξ : H) :
    ∃ μ : Measure (G → Bool), ∀ A : Finset G, A ⊆ F →
      μ (bitsToSet ⁻¹' inclusionEvent A) = ENNReal.ofReal (‖P A ξ‖ ^ 2) := by
  induction F using Finset.induction_on generalizing ξ with
  | empty =>
    refine ⟨ENNReal.ofReal (‖ξ‖ ^ 2) • Measure.dirac (fun _ => false),?_⟩
    intro A h
    have : A = ∅ := Finset.subset_empty.mp h
    simp [this,h₀,inclusionEvent]
  | @insert a F ha ih =>
    obtain ⟨μ,hμ⟩ := ih (Q a ξ)
    obtain ⟨ν,hν⟩ := ih (ξ - Q a ξ)
    refine ⟨μ.map (putBit a true) + ν.map (putBit a false),?_⟩
    intro A h
    by_cases hA : a ∈ A
    · have hs : A.erase a ⊆ F := by
        intro x hx
        exact (Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx)
      have he := (split_bits a μ ν (A.erase a) (Finset.notMem_erase _ _)).2
      rw [hμ _ hs,← hi _ _ (Finset.notMem_erase _ _),Finset.insert_erase hA] at he
      exact he
    have hs : A ⊆ F := by
      intro x hx
      exact (Finset.mem_insert.mp (h hx)).resolve_left (fun e => hA (e ▸ hx))
    rw [(split_bits a μ ν A hA).1,hμ _ hs,hν _ hs,map_sub,hc a A hA,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    simp only [sq]
    rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (ho a (P A ξ)),
      show Q a (P A ξ) + (P A ξ - Q a (P A ξ)) = P A ξ by abel]

theorem spectral_joint_law [Countable G] (ξ : H) (hx : ‖ξ‖ = 1) :
    ∃ μ : Measure (Set G), IsProbabilityMeasure μ ∧
      ∀ A, μ (inclusionEvent A) = ENNReal.ofReal (‖P A ξ‖ ^ 2) := by
  apply joint_law_exists
  intro F
  obtain ⟨μ,he⟩ := finite_joint_law Q P h₀ hi hc ho F ξ
  refine ⟨μ,⟨?_⟩,he⟩
  simpa [inclusionEvent,h₀,hx] using he ∅ (Finset.empty_subset F)

end
end Entropy
