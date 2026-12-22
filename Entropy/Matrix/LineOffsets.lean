import Entropy.Matrix.LineRate
import Mathlib.Data.ZMod.Basic
namespace Entropy
open FreeGroup Finset
noncomputable section
local notation "Γ" => FreeGroup Unit

def offsetClass (n : ℕ) (g : Γ) : ZMod n :=
  (FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd (1 : ZMod n)) g).toAdd

theorem offset_mul (n : ℕ) (g h : Γ) :
    offsetClass n (g*h) = offsetClass n g + offsetClass n h := by
  unfold offsetClass
  rw [_root_.map_mul]
  rfl

theorem offset_pow (n i : ℕ) : offsetClass n (of () ^ i) = i := by
  simp [offsetClass]

theorem offset_translate (n : ℕ) (g a : Γ) (j : ZMod n) :
    offsetClass n (g*a) = Equiv.addLeft (offsetClass n g) j ↔ offsetClass n a = j := by
  rw [offset_mul]
  exact add_right_inj _

theorem offset_disjoint {n : ℕ} [NeZero n] {g h : Γ} (hne : g ≠ h)
    (he : offsetClass n g = offsetClass n h) :
    Disjoint (leftSet g (lineBlock n)) (leftSet h (lineBlock n)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,eq⟩ := mem_map.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
  change h * of () ^ k = g * of () ^ i at eq
  have e := congrArg (offsetClass n) eq
  rw [offset_mul,offset_mul,offset_pow,offset_pow,he] at e
  have ee := congrArg ZMod.val (add_left_cancel e)
  rw [ZMod.val_natCast_of_lt (mem_range.mp hk),ZMod.val_natCast_of_lt (mem_range.mp hi)] at ee
  subst k
  exact hne (mul_right_cancel eq.symm)

theorem offset_count (n : ℕ) [NeZero n] : Fintype.card (ZMod n) = n := ZMod.card n
end
end Entropy
