import Entropy.Matrix.OffsetCover
namespace Entropy
open Finset FreeGroup
noncomputable section
set_option maxHeartbeats 1200000
local notation "Γ" => FreeGroup Unit
variable {F : Type} {n : ℕ} [NeZero n] (j : ZMod n)

theorem offset_arithmetic {a b m : ℕ} (ha : a < n*m) (hb : b < n) :
    b + n*(a/n) < n*m := by
  have h := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (show a < m*n by rwa [mul_comm])
  have e := Nat.mul_le_mul_left n h
  rw [Nat.mul_succ] at e
  omega

theorem offset_interval (m : ℕ) :
    offsetCover j (lineBlock (n*m)) = leftSet (of () ^ j.val) (lineBlock (n*m)) := by
  ext z
  constructor
  · intro h
    obtain ⟨g,hg,hz⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
    rw [offsetPiece,offset_pow] at hz
    split at hz
    next he =>
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
      refine mem_map.mpr ⟨of () ^ (b+n*(a/n)),mem_image.mpr
        ⟨_,mem_range.mpr (offset_arithmetic (mem_range.mp ha) (mem_range.mp hb)),rfl⟩,?_⟩
      change of () ^ j.val * of () ^ (b+n*(a/n)) = of () ^ a * of () ^ b
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast] at hv
      rw [← pow_add,← pow_add]
      congr 1
      have := Nat.mod_add_div a n
      omega
    next => exact (notMem_empty _ hz).elim
  intro hz
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  refine mem_biUnion.mpr ⟨of () ^ (j.val+n*(a/n)),mem_image.mpr
    ⟨_,mem_range.mpr (offset_arithmetic (mem_range.mp ha) j.val_lt),rfl⟩,?_⟩
  rw [offsetPiece,offset_pow,if_pos (by simp)]
  refine mem_map.mpr ⟨of () ^ (a%n),mem_image.mpr
    ⟨_,mem_range.mpr (Nat.mod_lt a (NeZero.pos n)),rfl⟩,?_⟩
  change of () ^ (j.val+n*(a/n)) * of () ^ (a%n) = of () ^ j.val * of () ^ a
  rw [← pow_add,← pow_add]
  congr 1
  have := Nat.mod_add_div a n
  omega
end
end Entropy
