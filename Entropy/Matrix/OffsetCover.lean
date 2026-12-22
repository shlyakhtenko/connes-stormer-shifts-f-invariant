import Entropy.Matrix.OffsetOneTests
namespace Entropy
open Finset FreeGroup
noncomputable section
set_option maxHeartbeats 1200000
local notation "Γ" => FreeGroup Unit
variable {F : Type} {n : ℕ} [NeZero n] (j : ZMod n)

def offsetPiece (g : Γ) :=
  if offsetClass n g = j then leftSet g (lineBlock n) else ∅

def offsetCover (A : Finset Γ) := A.biUnion (offsetPiece j)

theorem piece_disjoint {g h : Γ} (hne : g ≠ h) :
    Disjoint (offsetPiece j g) (offsetPiece j h) := by
  unfold offsetPiece
  split_ifs with hg hh
  · exact offset_disjoint hne (hg.trans hh.symm)
  all_goals simp

theorem piece_cover {g : Γ} {A : Finset Γ} (hg : g ∉ A) :
    Disjoint (offsetPiece j g) (offsetCover j A) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨h,hh,he⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (piece_disjoint j (show g ≠ h from fun e => hg (e.symm ▸ hh))) hx he

def offsetPack (A : Finset Γ) (x : Config (offsetCover j A) F) :
    Config A (Option (Config (lineBlock n) F)) := fun g =>
  if h : offsetClass n g.val = j then
    some fun i => x ⟨g.val*i.val,mem_biUnion.mpr ⟨g.val,g.property,by
      rw [offsetPiece,if_pos h]
      exact mem_map.mpr ⟨i.val,i.property,rfl⟩⟩⟩
  else none

omit [NeZero n] in
theorem offset_pack_inj (A : Finset Γ) :
    Function.Injective (offsetPack (F := F) j A) := by
  intro x y h
  funext z
  obtain ⟨a,ha⟩ := z
  obtain ⟨g,hg,h⟩ := mem_biUnion.mp ha
  unfold offsetPiece at h
  split at h
  next he =>
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    have eq := congrFun (show offsetPack j A x = offsetPack j A y from by assumption) ⟨g,hg⟩
    simp only [offsetPack,dif_pos he,Option.some.injEq] at eq
    exact congrFun eq ⟨i,hi⟩
  next => exact (notMem_empty _ h).elim

def offsetValid (A : Finset Γ) (y : Config A (Option (Config (lineBlock n) F))) :=
  ∀ g : A, (y g).isSome = true ↔ offsetClass n g.val = j

omit [NeZero n] in
theorem pack_valid (A : Finset Γ) (x : Config (offsetCover j A) F) :
    offsetValid j A (offsetPack j A x) := by
  intro g
  by_cases h : offsetClass n g.val = j <;> simp [offsetPack,h]

theorem valid_pack (A : Finset Γ) (y : Config A (Option (Config (lineBlock n) F)))
    (hy : offsetValid j A y) : y ∈ Set.range (offsetPack j A) := by
  have h (z : offsetCover j A) : ∃ g : A, ∃ i : lineBlock n,
      offsetClass n g.val = j ∧ g.val * i.val = z.val := by
    obtain ⟨g,hg,he⟩ := mem_biUnion.mp z.property
    unfold offsetPiece at he
    split at he
    next e =>
      obtain ⟨i,hi,hz⟩ := mem_map.mp he
      exact ⟨⟨g,hg⟩,⟨i,hi⟩,e,hz⟩
    next => exact (notMem_empty _ he).elim
  choose g i he hz using h
  let x : Config (offsetCover j A) F := fun z =>
    (y (g z)).get ((hy _).mpr (he z)) (i z)
  refine ⟨x,?_⟩
  funext a
  unfold offsetPack
  split
  next ha =>
    have hh := (hy a).mpr ha
    refine Eq.trans ?_ (Option.some_get hh)
    apply congrArg some
    funext k
    generalize hzk : (⟨a.val*k.val,_⟩ : offsetCover j A) = z
    have ek : a.val*k.val = z.val := congrArg Subtype.val hzk
    have eg : g z = a := by
      apply Subtype.ext
      by_contra hn
      have h1 : z.val ∈ offsetPiece j (g z).val := by
        rw [offsetPiece,if_pos (he z)]
        exact mem_map.mpr ⟨_,(i z).property,hz z⟩
      apply disjoint_left.mp (piece_disjoint j hn) h1
      rw [offsetPiece,if_pos ha]
      exact mem_map.mpr ⟨_,k.property,ek⟩
    have ei : i z = k := Subtype.ext (mul_left_cancel (a := (g z).val) (by
      rw [← eg] at ek
      exact (hz z).trans ek.symm))
    unfold x
    subst a
    rw [ei]
  next ha =>
    have hn := mt (hy a).mp ha
    cases e : y a <;> simp_all
end
end Entropy
