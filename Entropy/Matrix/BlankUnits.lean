import Entropy.Matrix.TensorWord
namespace Entropy
open Finset Matrix
noncomputable section
variable {I : Type} {T : AlgebraData}

def blankEntry (p : Prop) [Decidable p] (v : I → I → T) : Option I → Option I → T
  | none, none => if p then 0 else 1
  | some i, some j => if p then v i j else 0
  | _, _ => 0

theorem blank_commute {p q : Prop} [Decidable p] [Decidable q] (v w : I → I → T)
    (h : p → q → ∀ i j k l, Commute (v i j) (w k l)) (a b c d : Option I) :
    Commute (blankEntry p v a b) (blankEntry q w c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [blankEntry] <;>
    try split_ifs
  all_goals first | exact Commute.zero_left _ | exact Commute.zero_right _ |
      exact Commute.one_left _ | exact Commute.one_right _ | exact h (by assumption) (by assumption) _ _ _ _

theorem blank_gram [Fintype I] (p : Prop) [Decidable p] (v w : I → I → T)
    (h : ∀ i j, v i j = ∑ k, star (w k i) * w k j) (a b : Option I) :
    blankEntry p v a b = ∑ k, star (blankEntry p w k a) * blankEntry p w k b := by
  rw [Fintype.sum_option]
  cases a <;> cases b <;> by_cases hp : p <;> simp [blankEntry,hp,h]

theorem blank_normalized [Fintype I] (p : Prop) [Decidable p] (v : I → I → T)
    (h : ∑ i, v i i = 1) : ∑ i, blankEntry p v i i = 1 := by
  rw [Fintype.sum_option]
  by_cases hp : p <;> simp [blankEntry,hp,h]
end
end Entropy
