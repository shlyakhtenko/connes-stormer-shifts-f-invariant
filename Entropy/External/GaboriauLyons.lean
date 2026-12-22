import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Group.Arithmetic

namespace Entropy
open MeasureTheory
noncomputable section

abbrev RankTwo := FreeGroup (Fin 2)

instance rankTwoCountable : Countable RankTwo :=
  Function.Injective.countable FreeGroup.toWord_injective

variable {G : Type} [Group G]

def rerootMap (s : RankTwo) (i : RankTwo → G) (t : RankTwo) := (i s)⁻¹ * i (s*t)

/-- The external input used in Section 7. For a countable nonamenable group
supply the random embedding consequence of Gaboriau–Lyons, Theorem 1,
in the convention of the manuscript. -/
structure GaboriauLyonsInput (G : Type) [Group G] [MeasurableSpace G] where
  law : Measure (RankTwo → G)
  probability : IsProbabilityMeasure law
  rooted : ∀ᵐ i ∂law, i 1 = 1
  injective : ∀ᵐ i ∂law, Function.Injective i
  invariant : ∀ s, law.map (rerootMap s) = law

theorem reroot_identity (i : RankTwo → G) (hi : i 1 = 1) : rerootMap 1 i = i := by
  funext t
  simp [rerootMap,hi]

theorem reroot_root (s : RankTwo) (i : RankTwo → G) : rerootMap s i 1 = 1 := by
  simp [rerootMap]

theorem reroot_comp (s t : RankTwo) (i : RankTwo → G) :
    rerootMap t (rerootMap s i) = rerootMap (s*t) i := by
  funext u
  simp [rerootMap,mul_assoc]

theorem reroot_injective (s : RankTwo) {i : RankTwo → G} (hi : Function.Injective i) :
    Function.Injective (rerootMap s i) := by
  intro a b hab
  exact mul_left_cancel (hi (mul_left_cancel hab))

theorem reroot_range (s : RankTwo) (i : RankTwo → G) :
    Set.range (rerootMap s i) = (fun x => (i s)⁻¹ * x) '' Set.range i := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,⟨s*t,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨s⁻¹*t,by simp [rerootMap]⟩

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem reroot_measurable (s : RankTwo) : Measurable (rerootMap (G := G) s) := by
  exact measurable_pi_iff.mpr fun t =>
    (measurable_pi_apply s).inv.mul (measurable_pi_apply (s*t))

theorem reroot_preserving (r : GaboriauLyonsInput G) (s : RankTwo) :
    MeasurePreserving (rerootMap s) r.law r.law :=
  ⟨reroot_measurable s,r.invariant s⟩

omit [MeasurableMul₂ G] [MeasurableInv G] in
def subgroupInput [MeasurableSingletonClass G] (j : RankTwo →* G) (hj : Function.Injective j) : GaboriauLyonsInput G where
  law := Measure.dirac (⇑j)
  probability := inferInstance
  rooted := by rw [ae_dirac_eq]; exact map_one j
  injective := by rw [ae_dirac_eq]; exact hj
  invariant s := by
    have he : rerootMap s (⇑j) = ⇑j := by funext t; simp [rerootMap]
    rw [Measure.map_dirac,he]

end
end Entropy
