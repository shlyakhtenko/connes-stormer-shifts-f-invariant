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

theorem offset_nonzero (A : Finset Γ) (x y : Config A (Option (Config (lineBlock n) F)))
    (h : tensorWord (offsetUnits S u j) x y ≠ 0) :
    offsetValid j A x ∧ offsetValid j A y := by
  have hh (g : A) : (offsetUnits S u j).unit g.val (x g) (y g) ≠ 0 :=
    fun e => h (word_zero_slot _ x y g e)
  constructor <;> intro g <;> specialize hh g <;>
    cases ex : x g <;> cases ey : y g <;> by_cases e : offsetClass n g.val = j <;>
      simp [offsetUnits,blankEntry,ex,ey,e] at hh ⊢

omit [Fintype F] [DecidableEq F] in
theorem offset_unique {A : Finset Γ} (ha : lineBlock n ⊆ A)
    {k : ZMod n} {x : Config A (Option (Config (lineBlock n) F))}
    (h : offsetValid j A x) (h' : offsetValid k A x) : j = k := by
  let a : A := ⟨of () ^ j.val,ha (mem_image.mpr ⟨_,mem_range.mpr j.val_lt,rfl⟩)⟩
  have he : offsetClass n a.val = j := (offset_pow _ _).trans j.natCast_zmod_val
  exact he.symm.trans ((h' a).mp ((h a).mpr he))

def packingEmbedding (n : ℕ) [NeZero n] (F : Type) (A : Finset Γ) (ha : lineBlock n ⊆ A) :
    (Σ j : ZMod n, Config (offsetCover j A) F) ↪ Config A (Option (Config (lineBlock n) F)) where
  toFun z := offsetPack z.1 A z.2
  inj' := by
    rintro ⟨i,x⟩ ⟨k,y⟩ e
    change offsetPack i A x = offsetPack k A y at e
    have h := offset_unique i ha (pack_valid i A x) (by rw [e]; exact pack_valid k A y)
    subst k
    exact congrArg (Sigma.mk i) (offset_pack_inj i A e)
end
end Entropy
