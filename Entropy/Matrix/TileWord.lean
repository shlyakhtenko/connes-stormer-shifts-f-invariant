import Entropy.Matrix.OffsetCover
namespace Entropy
open Finset FreeGroup
noncomputable section
set_option maxHeartbeats 1200000
local notation "Γ" => FreeGroup Unit
variable {F : Type} {n : ℕ} [NeZero n] (j : ZMod n)

variable {T : AlgebraData}

def globalWord (s : SiteUnits Γ F T) (x y : Γ → F) (A : Finset Γ) :=
  A.noncommProd (fun g => s.unit g (x g) (y g)) (fun g _ h _ e => s.comm g h e _ _ _ _)

theorem global_word_eq (s : SiteUnits Γ F T) (x y : Γ → F) (A : Finset Γ) :
    globalWord s x y A = tensorWord s (A := A) (fun i => x i.val) (fun i => y i.val) := by
  apply noncommProd_congr rfl
  intro a ha
  simp [wordEntry,ha]

theorem tile_word {I : Type} (s : SiteUnits Γ F T) (r : SiteUnits Γ I T)
    (x y : Γ → F) (a b : Γ → I)
    (h : ∀ g, r.unit g (a g) (b g) = globalWord s x y (offsetPiece j g))
    (A : Finset Γ) :
    globalWord r a b A = globalWord s x y (offsetCover j A) := by
  induction A using Finset.induction_on with
  | empty => simp [globalWord,offsetCover]
  | @insert g A hg ih =>
    have e : offsetCover j (insert g A) = offsetPiece j g ∪ offsetCover j A := by
      simp [offsetCover]
    rw [e]
    unfold globalWord at *
    rw [noncommProd_insert_of_notMem _ _ _ _ hg,noncommProd_union_of_disjoint (piece_cover j hg),h,ih]

theorem word_zero_slot {I : Type} (s : SiteUnits Γ I T) {A : Finset Γ}
    (a b : Config A I) (g : A) (hz : s.unit g.val (a g) (b g) = 0) :
    tensorWord s a b = 0 := by
  unfold tensorWord
  rw [← Finset.mul_noncommProd_erase A g.property]
  simp [wordEntry,g.property,hz]
end
end Entropy
