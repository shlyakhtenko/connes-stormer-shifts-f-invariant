import Entropy.Tree.Sublinear
import Mathlib.Data.Fintype.EquivFin

namespace Entropy
open FreeGroup
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def letterIndex (s : ι × Bool) := (Fintype.equivFin (ι × Bool) s).val + 1

def headIndex : List (ι × Bool) → ℕ
  | [] => 0
  | a :: _ => letterIndex a

def turn : List (ι × Bool) → ℤ
  | [] => 0
  | (i,true) :: w => turn w - if headIndex w < letterIndex (i,false) then 1 else 0
  | (i,false) :: w => turn w + if headIndex w > letterIndex (i,true) then 1 else 0

def wordCut (n : ℤ) (k : ℕ) : Set (FreeGroup ι) :=
  {x | turn x.toWord < n ∨ turn x.toWord = n ∧ headIndex x.toWord < k}

omit [DecidableEq ι] in
theorem letterIndex_injective : Function.Injective (letterIndex (ι := ι)) := by
  intro s t h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.succ.inj h))

theorem reduced_head_ne {x : FreeGroup ι} {i : ι} {b : Bool} {w : List (ι × Bool)}
    (h : x.toWord = (i,b) :: w) : headIndex w ≠ letterIndex (i,!b) := by
  have hr := isReduced_toWord (x := x)
  rw [h] at hr
  cases w with
  | nil => simp [headIndex,letterIndex]
  | cons s t =>
    intro he
    have hs : s = (i,!b) := letterIndex_injective he
    subst s
    simp [FreeGroup.IsReduced] at hr

theorem translate_cuts (i : ι) (n : ℤ) (x : FreeGroup ι) :
    (of i * x ∈ wordCut n (letterIndex (i,true)) ↔
      x ∈ wordCut n (letterIndex (i,false) + 1)) ∧
    (of i * x ∈ wordCut n (letterIndex (i,true) + 1) ↔
      x ∈ wordCut (n+1) (letterIndex (i,false))) := by
  rcases word_step i x with h|h
  · have he := reduced_head_ne h
    simp only [Bool.not_true] at he
    simp only [wordCut,Set.mem_setOf_eq,h,turn,headIndex.eq_2]
    split_ifs <;> omega
  · have he := reduced_head_ne h
    simp only [Bool.not_false] at he
    simp only [wordCut,Set.mem_setOf_eq,h,turn,headIndex.eq_2]
    split_ifs <;> omega

theorem cut_mono (n : ℤ) : Monotone (wordCut (ι := ι) n) := by
  intro k l h x hx
  simp only [wordCut,Set.mem_setOf_eq] at hx ⊢
  omega

theorem cut_next (n : ℤ) (k l : ℕ) :
    wordCut (ι := ι) n k ⊆ wordCut (n+1) l := by
  intro x hx
  simp only [wordCut,Set.mem_setOf_eq] at hx ⊢
  omega

theorem ray_avoids_gap {r : ℕ} {i : ι} {s : Bool} {x : FreeGroup ι} (h : x ∈ ray r i s)
    (n : ℤ) : x ∉ wordCut (n+1) (letterIndex (i,s)) \ wordCut n (letterIndex (i,s)+1) := by
  obtain ⟨_,w,hw⟩ := ray_head h
  have he : headIndex x.toWord = letterIndex (i,s) := by rw [hw]; rfl
  simp only [Set.mem_diff,wordCut,Set.mem_setOf_eq,he]
  omega

end
end Entropy
