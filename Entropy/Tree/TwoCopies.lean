import Entropy.Tree.Connected
import Mathlib.Data.Finset.Sum

namespace Entropy
open Finset FreeGroup
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
local notation "G" => FreeGroup ι

def both (i : ι) : Equiv.Perm (G ⊕ G) := Equiv.sumCongr (shift i) (shift i)

omit [Fintype ι] in
theorem expand_both (i : ι) (A B : Finset (FreeGroup ι)) :
    expand both i (A.disjSum B) = (expand shift i A).disjSum (expand shift i B) := by
  ext x
  cases x <;> simp [expand, mem_map_equiv, both]

theorem size_both (A B : Finset (FreeGroup ι)) :
    F (both (ι := ι)) size (A.disjSum B) = F shift size A + F shift size B := by
  simp only [F, expand_both, size, card_disjSum, Nat.cast_add, sum_add_distrib]
  ring

variable {L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ} {A B : Finset (FreeGroup ι)}

theorem left_antitone (hl : Submodular L)
    (hi : ∀ i U, L (U.map (Entropy.both i).toEmbedding) = L U)
    (V : Finset (FreeGroup ι)) (ha : Rooted A) (hb : Rooted B) (hab : A ⊆ B) :
    F (both (ι := ι)) L (B.disjSum V) ≤ F (both (ι := ι)) L (A.disjSum V) := by
  refine rooted_chain (fun C => F (both (ι := ι)) L (C.disjSum V)) ?_ ha hb hab
  intro U x hu hx hr
  have he : (insert x U).disjSum V = insert (Sum.inl x) (U.disjSum V) := by
    ext z
    cases z <;> simp
  dsimp only
  rw [he]
  apply F_insert_le both hl hi (by simpa using hx)
  rw [← he, size_both, size_both, rooted_size hu, rooted_size hr]

theorem right_antitone (hl : Submodular L)
    (hi : ∀ i U, L (U.map (Entropy.both i).toEmbedding) = L U)
    (V : Finset (FreeGroup ι)) (ha : Rooted A) (hb : Rooted B) (hab : A ⊆ B) :
    F (both (ι := ι)) L (V.disjSum B) ≤ F (both (ι := ι)) L (V.disjSum A) := by
  refine rooted_chain (fun C => F (both (ι := ι)) L (V.disjSum C)) ?_ ha hb hab
  intro U x hu hx hr
  have he : V.disjSum (insert x U) = insert (Sum.inr x) (V.disjSum U) := by
    ext z
    cases z <;> simp
  dsimp only
  rw [he]
  apply F_insert_le both hl hi (by simpa using hx)
  rw [← he, size_both, size_both, rooted_size hu, rooted_size hr]

def twoF (L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ) (m n : ℕ) : ℝ :=
  F (both (ι := ι)) L ((ball ι m).disjSum (ball ι n))

theorem two_diag (hl : Submodular L)
    (hi : ∀ i U, L (U.map (Entropy.both i).toEmbedding) = L U) :
    infValue (fun n => twoF L n n) = ⨅ n, infValue (fun m => twoF L m n) :=
  diag_infValue
    (fun _ _ _ h => left_antitone hl hi _ (ball_rooted _) (ball_rooted _) (ball_mono h))
    (fun _ _ _ h => right_antitone hl hi _ (ball_rooted _) (ball_rooted _) (ball_mono h))

end
end Entropy
