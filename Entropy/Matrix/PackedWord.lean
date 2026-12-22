import Entropy.Matrix.TileWord
namespace Entropy
open Finset FreeGroup
noncomputable section
set_option maxHeartbeats 1200000
local notation "Γ" => FreeGroup Unit
variable {F : Type} {n : ℕ} [NeZero n] (j : ZMod n)

open Matrix
variable {T : AlgebraData} (S : TensorSystem Γ T) [Fintype F] [DecidableEq F]
  (u : Channel (fullMatrix (Config (lineBlock n) F)) (S.block (lineBlock n)).toAlgebraData)
  (s : SiteUnits Γ F T)
  (hu : ∀ x y, S.incl (lineBlock n) (u (single x y 1)) = tensorWord s x y)
  (hs : ∀ g a i k, s.unit (g*a) i k = S.shift g (s.unit a i k))

def globalPack (x : Γ → F) (g : Γ) : Option (Config (lineBlock n) F) :=
  if offsetClass n g = j then some (fun i => x (g*i.val)) else none

include hu hs in
theorem pack_slot (x y : Γ → F) (g : Γ) :
    (offsetUnits S u j).unit g (globalPack j x g) (globalPack j y g) =
      globalWord s x y (offsetPiece j g) := by
  by_cases e : offsetClass n g = j
  · simp only [globalPack,e,if_true,offsetUnits,blankEntry,wordSlot,hu,offsetPiece]
    rw [global_word_eq]
    have eq (z : Γ → F) :
        mapConfig (Equiv.mulLeft g) (lineBlock n) (fun i => z (g*i.val)) =
        fun i => z i.val := by
      funext i
      change z (g*(g⁻¹*i.val)) = _
      rw [mul_inv_cancel_left]
    rw [← tensorWord_shift s (Equiv.mulLeft g) (S.shift g) (hs g),eq,eq]
    rfl
  simp [offsetPiece,e,globalPack,offsetUnits,blankEntry,globalWord]

omit [NeZero n] [Fintype F] [DecidableEq F] in
theorem pack_global (A : Finset Γ) (x : Γ → F) :
    offsetPack j A (fun i => x i.val) = fun g => globalPack j x g.val := by
  funext g
  by_cases e : offsetClass n g.val = j <;> simp [offsetPack,globalPack,e]

include hu hs in
theorem packed_word [Nonempty F] (A : Finset Γ) (x y : Config (offsetCover j A) F) :
    tensorWord (offsetUnits S u j) (offsetPack j A x) (offsetPack j A y) =
      tensorWord s x y := by
  have ext (z : Config (offsetCover j A) F) : ∃ w : Γ → F, (fun i : offsetCover j A => w i.val) = z := by
    refine ⟨fun g => if h : g ∈ offsetCover j A then z ⟨g,h⟩ else Classical.arbitrary F,?_⟩
    funext i
    simp [i.property]
  obtain ⟨x',rfl⟩ := ext x
  obtain ⟨y',rfl⟩ := ext y
  rw [pack_global,pack_global,← global_word_eq,← global_word_eq]
  exact tile_word j s _ x' y' _ _ (pack_slot j S u s hu hs x' y') A
end
end Entropy
