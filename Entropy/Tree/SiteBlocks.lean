import Entropy.Tree.Strip

namespace Entropy
open MeasureTheory Filter
noncomputable section
variable {G : Type} (f : ℕ → G) (i : RankTwo → G)

/-- The embedded copy with the first j elements of the ambient enumeration removed. -/
def siteBlocks (j : ℕ) : Set G :=
  Set.range i \ (f '' Set.Iio j)

theorem siteBlocks_subset (j : ℕ) : siteBlocks f i j ⊆ Set.range i :=
  Set.diff_subset

theorem siteBlocks_infinite (e : ℕ ↪ RankTwo) (hi : Function.Injective i) (j : ℕ) :
    (siteBlocks f i j).Infinite := by
  have h : (Set.range i).Infinite :=
    (Set.infinite_range_of_injective (hi.comp e.injective)).mono
      (by rintro _ ⟨k,rfl⟩; exact ⟨e k,rfl⟩)
  exact h.diff ((Set.finite_Iio j).image f)

theorem siteBlocks_antitone : Antitone (siteBlocks f i) := by
  intro j k hj x hx
  exact ⟨hx.1,fun h => hx.2 (Set.image_mono (Set.Iio_subset_Iio hj) h)⟩

theorem blocks_escape (hf : Function.Surjective f) (x : G) :
    ∀ᶠ j in atTop, x ∉ siteBlocks f i j := by
  obtain ⟨k,rfl⟩ := hf x
  filter_upwards [eventually_gt_atTop k] with j hj
  exact fun hx => hx.2 ⟨k,hj,rfl⟩

theorem measurable_siteBlocks [MeasurableSpace G] [MeasurableSingletonClass G] (j : ℕ) :
    Measurable (fun w : RankTwo → G => siteBlocks f w j) := by
  apply measurable_set_iff.mpr
  intro x
  apply measurableSet_setOf.mp
  have he : {w : RankTwo → G | x ∈ Set.range w} =
      ⋃ k : RankTwo, {w | w k = x} := by ext w; simp [Set.mem_range]
  change MeasurableSet ({w : RankTwo → G | x ∈ Set.range w} ∩
    {w : RankTwo → G | x ∉ f '' Set.Iio j})
  rw [he]
  exact (MeasurableSet.iUnion (fun k => (measurable_pi_apply _) (measurableSet_singleton _))).inter
    (measurableSet_setOf.mpr measurable_const)

end
end Entropy
