import Entropy.Matrix.EnlargedBlocks
import Entropy.Tree.ConditionalLimit
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Entropy
open MeasureTheory Finset
noncomputable section
variable {G : Type} [Group G] [DecidableEq G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [Countable G] (f : ℕ → G) (n : ℕ)

theorem image_block_measurable (s : RankTwo) (x : G) :
    Measurable (fun i => x ∈ imageBlock f n i s) := by
  simp only [image_block_mem]
  exact Measurable.exists fun j => measurable_const.and
    ((((measurable_of_countable (fun y => y*f j)).comp (measurable_pi_apply s)).eq_const x).and
      ((measurable_set_mem x).comp (measurable_enlargement f j)).not)

omit [DecidableEq G] [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem measurable_finite_test {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    (B : Ω → Finset G) (hb : ∀ x, Measurable (fun i => x ∈ B i)) (a : Finset G → T) :
    Measurable (fun i => a (B i)) := by
  intro S _
  have he : (fun i => a (B i)) ⁻¹' S = {i | ∃ F : Finset G, a F ∈ S ∧ ∀ x, x ∈ B i ↔ x ∈ F} := by
    ext i
    constructor
    · intro h
      exact ⟨B i,h,fun _ => Iff.rfl⟩
    rintro ⟨F,h,e⟩
    change a (B i) ∈ S
    rwa [Finset.ext e]
  rw [he]
  apply measurableSet_setOf.mpr
  exact Measurable.exists fun F => measurable_const.and
    (Measurable.forall fun x => (hb x).iff measurable_const)

variable [MeasurableMul₂ G] [MeasurableInv G] (r : GaboriauLyonsInput G)

theorem mean_block_card (s : RankTwo) :
    (∫ i, ((imageBlock f n i s).card : ℝ) ∂r.law) =
      ∫ i, ((imageBlock f n i 1).card : ℝ) ∂r.law := by
  let a := fun i => ((imageBlock f n i 1).card : ℝ)
  have hm : Measurable a := measurable_finite_test _ (image_block_measurable f n 1)
    (fun F => (F.card : ℝ))
  have he := integral_map (reroot_measurable (G := G) s).aemeasurable
    (hm.aestronglyMeasurable (μ := r.law.map (rerootMap s)))
  rw [r.invariant s] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards with i
  unfold a
  rw [image_block_reroot,mul_one,card_image_of_injective _ (fun _ _ h => mul_left_cancel h)]

theorem mean_block_union (hn : 0 < n) (hf : f 0 = 1) (A : Finset RankTwo) :
    (∫ i, ((A.biUnion (imageBlock f n i)).card : ℝ) ∂r.law) =
      (∫ i, ((imageBlock f n i 1).card : ℝ) ∂r.law) * A.card := by
  letI := r.probability
  have hi (s : RankTwo) : Integrable (fun i => ((imageBlock f n i s).card : ℝ)) r.law := by
    apply Integrable.mono' (integrable_const (n : ℝ))
      (measurable_finite_test _ (image_block_measurable f n s)
        (fun F => (F.card : ℝ))).aestronglyMeasurable
    filter_upwards with i
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (image_block_size f n i s hn hf).2
  calc
    _ = ∫ i, ∑ s ∈ A, ((imageBlock f n i s).card : ℝ) ∂r.law := by
      apply integral_congr_ae
      filter_upwards [r.injective] with i h
      rw [card_biUnion (fun _ _ _ _ hst => image_blocks_disjoint f n i h hst),Nat.cast_sum]
    _ = _ := by
      rw [integral_finsetSum _ (fun s _ => hi s)]
      simp only [mean_block_card f n r,sum_const,nsmul_eq_mul,mul_comm]
omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem measurable_block_union (A : Finset RankTwo) (a : Finset G → ℝ) :
    Measurable (fun i => a (A.biUnion (imageBlock f n i))) := by
  apply measurable_finite_test
  intro x
  simp only [mem_biUnion]
  exact Measurable.exists fun s => measurable_const.and (image_block_measurable f n s x)

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
    [MeasurableMul₂ G] [MeasurableInv G] in
theorem block_union_reroot (i : RankTwo → G) (s : RankTwo) (A : Finset RankTwo) :
    A.biUnion (imageBlock f n (rerootMap s i)) =
      ((leftSet s A).biUnion (imageBlock f n i)).map (Equiv.mulLeft (i s)⁻¹).toEmbedding := by
  ext x
  simp only [leftSet,mem_map,mem_biUnion,image_block_reroot,mem_image,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨t,ht,y,hy,rfl⟩
    exact ⟨y,⟨s*t,⟨t,ht,rfl⟩,hy⟩,rfl⟩
  rintro ⟨y,⟨_,⟨t,ht,rfl⟩,hy⟩,rfl⟩
  exact ⟨t,ht,y,hy,rfl⟩

theorem mean_block_invariant (a : Finset G → ℝ) (ha : ∀ (g : G) (A : Finset G), a (A.map (Equiv.mulLeft g).toEmbedding) = a A)
    (s : RankTwo) (A : Finset RankTwo) :
    (∫ i, a ((leftSet s A).biUnion (imageBlock f n i)) ∂r.law) =
      ∫ i, a (A.biUnion (imageBlock f n i)) ∂r.law := by
  have he := integral_map (reroot_measurable (G := G) s).aemeasurable
    ((measurable_block_union f n A a).aestronglyMeasurable (μ := r.law.map (rerootMap s)))
  rw [r.invariant s] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards with i
  rw [block_union_reroot,ha]
end
end Entropy
