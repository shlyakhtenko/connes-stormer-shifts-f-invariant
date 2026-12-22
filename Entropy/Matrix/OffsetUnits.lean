import Entropy.Matrix.ShiftBlockCommute
import Entropy.Matrix.BlankUnits
import Entropy.Matrix.MeanFamily
namespace Entropy
open Finset Matrix
noncomputable section
set_option maxHeartbeats 1500000
local notation "Γ" => FreeGroup Unit
variable {T M : AlgebraData} (S : TensorSystem Γ T) {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (u : Channel (fullMatrix I) (S.block (lineBlock n)).toAlgebraData)

omit [NeZero n] [Fintype I] [DecidableEq I] [Nonempty I] in
def wordSlot (v : I → I → S.block (lineBlock n)) (g : Γ) (a b : I) :=
  S.shift g (S.incl (lineBlock n) (v a b))

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem slot_commute (v w : I → I → S.block (lineBlock n)) {g h : Γ}
    (hne : g ≠ h) (he : offsetClass n g = offsetClass n h) (i j k l : I) :
    Commute (wordSlot S v g i j) (wordSlot S w h k l) := by
  apply shift_block_commute
  intro a ha b hb e
  exact disjoint_left.mp (offset_disjoint hne he)
    (mem_map.mpr ⟨a,ha,show g*a = g*a from rfl⟩) (mem_map.mpr ⟨b,hb,e.symm⟩)

def offsetUnits (j : ZMod n) : SiteUnits Γ (Option I) T where
  unit g := blankEntry (offsetClass n g = j) (wordSlot S (fun a b => u (single a b 1)) g)
  comm _ _ hne := blank_commute _ _ (fun hg hh => slot_commute S _ _ hne (hg.trans hh.symm))

theorem offset_channel (j : ZMod n) (A : Finset Γ) :
    ∃ w : Channel (fullMatrix (Config A (Option I))) T, ∀ x y,
      w (single x y 1) = tensorWord (offsetUnits S u j) x y := by
  obtain ⟨b,hb⟩ := unit_gram u
  let c := fun g => blankEntry (offsetClass n g = j) (wordSlot S b g)
  have he (g : Γ) (x y : Option I) : (offsetUnits S u j).unit g x y =
      ∑ k, star (c g k x) * c g k y := by
    apply blank_gram
    intro i l
    simp only [wordSlot,hb,map_sum,map_mul,map_star]
  have hc (g h : Γ) (hne : g ≠ h) :
      ∀ i l x y, Commute (c g i l) ((offsetUnits S u j).unit h x y) :=
    blank_commute _ _ (fun hg hh => slot_commute S _ _ hne (hg.trans hh.symm))
  obtain ⟨L,fl,d,hd⟩ := word_gram (offsetUnits S u j) c he hc A
  have hu : ∑ i, tensorWord (offsetUnits S u j) (A := A) i i = 1 := by
    apply word_normalized
    intro g
    apply blank_normalized
    simp only [wordSlot,← map_sum,Matrix.sum_single_one,u.unital,map_one]
  refine ⟨gramChannel _ d hd hu,fun i l => ?_⟩
  exact fromUnits_single _ _ _

omit [Nonempty I] in
theorem offset_shift (j : ZMod n) (g a : Γ) (x y : Option I) :
    (offsetUnits S u (Equiv.addLeft (offsetClass n g) j)).unit (Equiv.mulLeft g a) x y =
      S.shift g ((offsetUnits S u j).unit a x y) := by
  change blankEntry (offsetClass n (g*a) = Equiv.addLeft (offsetClass n g) j) _ x y = _
  cases x <;> cases y <;> simp only [offsetUnits,blankEntry,offset_translate,wordSlot,
    map_zero] <;> split_ifs <;> simp
end
end Entropy
