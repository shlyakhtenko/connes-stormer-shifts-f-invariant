import Entropy.Matrix.BlockVanishing
import Entropy.Matrix.BlockExpectation

namespace Entropy
open MeasureTheory Filter
noncomputable section
variable {G : Type} [Group G] [DecidableEq G] [Countable G]
  [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableMul₂ G] [MeasurableInv G]
  (f : ℕ → G) (n : ℕ) (r : GaboriauLyonsInput G)
  (d : (RankTwo → G) → Finset RankTwo → ℝ) (t : ℝ)

def blockMean := ∫ i, ((imageBlock f n i 1).card : ℝ) ∂r.law

def regionError (A : Finset RankTwo) (i : RankTwo → G) :=
  d i A + size (A.biUnion (imageBlock f n i)) * t

theorem region_error_integral (hn : 0 < n) (hf : f 0 = 1) (A : Finset RankTwo)
    (hd : Integrable (fun i => d i A) r.law) :
    Integrable (regionError f n d t A) r.law ∧
    (∫ i, regionError f n d t A i ∂r.law) = excess (meanSite r.law d) (blockMean f n r * t) A := by
  letI := r.probability
  have hi : Integrable (fun i => size (A.biUnion (imageBlock f n i))) r.law := by
    apply Integrable.mono' (integrable_const ((A.card : ℝ) * n))
      (measurable_block_union f n A size).aestronglyMeasurable
    filter_upwards with i
    unfold size
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hb : (A.biUnion (imageBlock f n i)).card ≤ A.card * n := by
      refine Finset.card_biUnion_le.trans ?_
      simpa using (Finset.sum_le_sum (s := A) (f := fun s => (imageBlock f n i s).card)
        (g := fun _ => n) (fun s _ => (image_block_size f n i s hn hf).2))
    exact_mod_cast hb
  refine ⟨hd.add (hi.mul_const t),?_⟩
  unfold regionError excess meanSite blockMean
  rw [integral_add hd (hi.mul_const t),integral_mul_const]
  unfold size
  rw [mean_block_union f n r hn hf A]
  ring

theorem root_error_zero (hn : 0 < n) (hf : f 0 = 1)
    (hd : Integrable (fun i => d i {1}) r.law)
    (hp : ∀ᵐ i ∂r.law, 0 ≤ regionError f n d t {1} i)
    (hz : excess (meanSite r.law d) (blockMean f n r * t) {1} = 0) :
    ∀ᵐ i ∂r.law, d i {1} + size (imageBlock f n i 1) * t = 0 := by
  obtain ⟨hi,he⟩ := region_error_integral f n r d t hn hf {1} hd
  have h := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp (he.trans hz)
  filter_upwards [h] with i hi'
  simpa [regionError] using hi'
end
end Entropy
