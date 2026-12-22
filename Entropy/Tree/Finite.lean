import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-set inequalities for Sections 2 and 3. No sign assumption on any increment. -/
namespace Entropy
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

/-- The union/intersection form, convenient for applying strong subadditivity. -/
def Submodular (a : Finset α → ℝ) : Prop :=
  ∀ U V, a (U ∪ V) + a (U ∩ V) ≤ a U + a V

/-- A block disjoint from the larger conditioning set can be added all at once. -/
theorem Submodular.block {a : Finset α → ℝ} (ha : Submodular a)
    {U V W : Finset α} (h : U ⊆ V) (hd : Disjoint W V) :
    a (V ∪ W) - a V ≤ a (U ∪ W) - a U := by
  have h₁ : (U ∪ W) ∪ V = V ∪ W := by
    rw [union_right_comm, union_eq_right.mpr h]
  have h₂ : (U ∪ W) ∩ V = U := by
    rw [union_inter_distrib_right, inter_eq_left.mpr h, disjoint_iff_inter_eq_empty.mp hd,
      union_empty]
  have b := ha (U ∪ W) V
  rw [h₁, h₂] at b
  linarith

theorem Submodular.increment {a : Finset α → ℝ} (ha : Submodular a)
    {U V : Finset α} {x : α} (h : U ⊆ V) (hx : x ∉ V) :
    a (insert x V) - a V ≤ a (insert x U) - a U := by
  simpa using ha.block h (disjoint_singleton_left.mpr hx)

/-- Charge exactly one increment per new vertex, including when its cost is negative. -/
theorem Submodular.charge {a : Finset α → ℝ} (ha : Submodular a)
    {U V : Finset α} (h : U ⊆ V) (x : α) :
    a (insert x V) - a V ≤
      ((insert x V).card - (V.card : ℝ)) * (a (insert x U) - a U) := by
  by_cases hx : x ∈ V
  · simp [hx]
  · simpa [card_insert_of_notMem hx] using ha.increment h hx

variable [Fintype ι] (s : ι → Equiv.Perm α)

def expand (i : ι) (A : Finset α) := A ∪ A.map (s i).toEmbedding

/-- The finite Bowen functional. Use the diagonal permutation on a sum for two copies. -/
def F (a : Finset α → ℝ) (A : Finset α) : ℝ :=
  (1 - 2 * (Fintype.card ι : ℝ)) * a A + ∑ i, a (expand s i A)

def size (A : Finset α) : ℝ := A.card

theorem F_size_mul (A : Finset α) (hA : F s size A = 1) (H : ℝ) :
    F s (fun U => size U * H) A = H := by
  unfold F at *
  rw [← sum_mul, ← mul_assoc, ← add_mul, hA, one_mul]

/-- Monotonicity under one insertion whenever the edge count is preserved.
This includes a leaf added in either component of a disjoint union of trees. -/
theorem F_insert_le {a : Finset α → ℝ} (ha : Submodular a)
    (hinv : ∀ i U, a (U.map (s i).toEmbedding) = a U) {A : Finset α} {x : α}
    (hx : x ∉ A) (hcount : F s size (insert x A) = F s size A) :
    F s a (insert x A) ≤ F s a A := by
  let δ := a (insert x A) - a A
  have hstep (i : ι) :
      a (expand s i (insert x A)) - a (expand s i A) ≤
        (size (expand s i (insert x A)) - size (expand s i A)) * δ := by
    have h₁ := ha.charge (show A ⊆ expand s i A from subset_union_left) x
    have h₂ := ha.charge (show A.map (s i).toEmbedding ⊆ insert x (expand s i A) from
      Subset.trans subset_union_right (subset_insert _ _)) ((s i) x)
    have hv : a (insert ((s i) x) (A.map (s i).toEmbedding)) = a (insert x A) := by
      simpa using hinv i (insert x A)
    rw [hv, hinv] at h₂
    have he : expand s i (insert x A) = insert ((s i) x) (insert x (expand s i A)) := by
      simp [expand, insert_comm]
    rw [he]
    unfold size
    dsimp [δ]
    linarith
  have hs := sum_le_sum (s := univ) (fun i _ => hstep i)
  rw [← sum_mul, sum_sub_distrib, sum_sub_distrib] at hs
  unfold F at hcount ⊢
  have hc : size (insert x A) = size A + 1 := by simp [size, hx]
  rw [hc] at hcount
  dsimp [δ] at hs
  linarith [congrArg (fun t : ℝ => t * (a (insert x A) - a A)) hcount]

end
end Entropy

namespace Entropy
open Finset
variable {α : Type*} [DecidableEq α]

/-- Equivalence with the one-point convention in Section 2. -/
theorem submodular_iff {a : Finset α → ℝ} :
    Submodular a ↔ ∀ (U V : Finset α) (x : α), U ⊆ V → x ∉ V →
      a (insert x V) - a V ≤ a (insert x U) - a U := by
  refine ⟨fun ha _ _ _ h hx => ha.increment h hx, fun h U V => ?_⟩
  have add (W : Finset α) (hd : Disjoint W V) :
      a (V ∪ W) - a V ≤ a ((U ∩ V) ∪ W) - a (U ∩ V) := by
    induction W using Finset.induction_on with
    | empty => simp
    | @insert x W hx ih =>
      rw [disjoint_insert_left] at hd
      have hs : (U ∩ V) ∪ W ⊆ V ∪ W := union_subset_union inter_subset_right (Subset.refl _)
      have hh := h _ _ x hs (by simp [hd.1, hx])
      rw [union_insert, union_insert]
      linarith [ih hd.2]
  have hh := add (U \ V) sdiff_disjoint
  have he : (U ∩ V) ∪ (U \ V) = U := by ext; simp; tauto
  have hu : V ∪ (U \ V) = U ∪ V := by ext; simp; tauto
  rw [he, hu] at hh
  linarith

end Entropy
