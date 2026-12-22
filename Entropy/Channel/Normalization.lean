import Entropy.Tree.Exchange
import Entropy.Tree.Balls

namespace Entropy
noncomputable section
open scoped Classical
variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- A missing value records the absence of an admissible difference. -/
def channelValue (h c : Finset (FreeGroup ι) → ℝ) : Option EReal :=
  if f h ≠ ⊥ ∨ f c ≠ ⊥ then some (f h - f c) else none

def summablePair (x y : EReal) : Prop :=
  ¬ (x = ⊤ ∧ y = ⊥) ∧ ¬ (x = ⊥ ∧ y = ⊤)

def normalizeCenter (whole center : Option EReal) : Option EReal := do
  let x ← whole
  let y ← center
  if summablePair x y then some ((↑((2 : ℝ)⁻¹) : EReal) * (x + y)) else none

def leftRightValue (h c hz cz : Finset (FreeGroup ι) → ℝ) :=
  normalizeCenter (channelValue h c) (channelValue hz cz)

theorem channel_undefined (h c : Finset (FreeGroup ι) → ℝ) :
    channelValue h c = none ↔ f h = ⊥ ∧ f c = ⊥ := by
  simp [channelValue]

theorem normalize_defined (x y : Option EReal) :
    (∃ z, normalizeCenter x y = some z) ↔
      ∃ a b, x = some a ∧ y = some b ∧ summablePair a b := by
  cases x <;> cases y <;> simp [normalizeCenter]

theorem normalize_same (x : Option EReal) : normalizeCenter x x = x := by
  cases x with
  | none => rfl
  | some x =>
    have he : summablePair x x := by
      unfold summablePair
      constructor <;> rintro ⟨rfl,h⟩ <;> simp at h
    have hh : (↑((2 : ℝ)⁻¹) : EReal) * (x + x) = x := by
      induction x
      · simp [EReal.coe_mul_bot_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)]
      · rw [← EReal.coe_add,← EReal.coe_mul]
        congr 1
        ring
      · simp [EReal.coe_mul_top_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)]
    simp [normalizeCenter,he,hh]

theorem normalize_finite (x y : ℝ) :
    normalizeCenter (some (x : EReal)) (some (y : EReal)) =
      some (((x + y) / 2 : ℝ) : EReal) := by
  simp [normalizeCenter,summablePair,← EReal.coe_add,← EReal.coe_mul]
  ring

theorem leftRight_commutative (h c : Finset (FreeGroup ι) → ℝ) :
    leftRightValue h c h c = channelValue h c := normalize_same _

theorem leftRight_transport {h c hz cz h' c' hz' cz' : Finset (FreeGroup ι) → ℝ}
    (hw : channelValue h c = channelValue h' c')
    (hz'' : channelValue hz cz = channelValue hz' cz') :
    leftRightValue h c hz cz = leftRightValue h' c' hz' cz' :=
  congrArg₂ normalizeCenter hw hz''

end
end Entropy
