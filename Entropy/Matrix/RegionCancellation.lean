import Entropy.Matrix.RootError

namespace Entropy
open MeasureTheory Filter Real
noncomputable section
set_option maxHeartbeats 850000
local notation "D" => Finset RankTwo
variable {G : Type} [Group G] [DecidableEq G] [Countable G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableMul₂ G] [MeasurableInv G]
  (f : ℕ → G) (n : ℕ) (r : GaboriauLyonsInput G)

theorem region_cancellation (hn : 0 < n) (hf : f 0 = 1)
    {L P : Finset (RankTwo ⊕ RankTwo) → ℝ} {c a : D → ℝ}
    (d b : (RankTwo → G) → D → ℝ) (s t : ℝ)
    (h : ExchangeSide L c (meanSite r.law d) (blockMean f n r * s) (blockMean f n r * t))
    (k : ExchangeSide P a (meanSite r.law b) (blockMean f n r * t) (blockMean f n r * s))
    (hpos : 0 ≤ Entropy.f (fun A => pairEval L A A) + Entropy.f (fun A => pairEval P A A))
    (hd : ∀ A, Integrable (fun i => d i A) r.law)
    (hb : ∀ A, Integrable (fun i => b i A) r.law)
    (C : ℝ) (hc : 0 ≤ C)
    (he : ∀ A, ∀ᵐ i ∂r.law, 0 ≤ regionError f n d t A i ∧ 0 ≤ regionError f n b s A i ∧
      regionError f n d t A i + regionError f n b s A i ≤
        C * log (1 + size (A.biUnion (imageBlock f n i)))) :
    ∀ᵐ i ∂r.law, ∀ A, regionError f n d t A i = 0 ∧ regionError f n b s A i = 0 := by
  letI := r.probability
  have hd' := fun A => region_error_integral f n r d t hn hf A (hd A)
  have hb' := fun A => region_error_integral f n r b s hn hf A (hb A)
  have hu (A : D) : excess (meanSite r.law d) (blockMean f n r * t) A +
      excess (meanSite r.law b) (blockMean f n r * s) A ≤ C * log (1 + n * size A) := by
    rw [← (hd' A).2,← (hb' A).2,← integral_add (hd' A).1 (hb' A).1]
    have hm : ∀ᵐ i ∂r.law, regionError f n d t A i + regionError f n b s A i ≤
        C * log (1 + n * size A) := by
      filter_upwards [he A] with i h'
      refine h'.2.2.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hc)
      · unfold size
        positivity
      apply add_le_add_right
      unfold size
      have hz : (A.biUnion (imageBlock f n i)).card ≤ n * A.card := by
        refine Finset.card_biUnion_le.trans ?_
        simpa [mul_comm] using (Finset.sum_le_sum (s := A) (f := fun g => (imageBlock f n i g).card)
          (g := fun _ => n) (fun g _ => (image_block_size f n i g hn hf).2))
      exact_mod_cast hz
    simpa using integral_mono_ae ((hd' A).1.add (hb' A).1) (integrable_const _) hm
  have hz := block_error_vanishing h k hpos n C hc hu
  apply ae_all_iff.mpr
  intro A
  have h₁ := (integral_eq_zero_iff_of_nonneg_ae
    ((he A).mono fun _ hx => hx.1) (hd' A).1).mp ((hd' A).2.trans (hz A).1)
  have h₂ := (integral_eq_zero_iff_of_nonneg_ae
    ((he A).mono fun _ hx => hx.2.1) (hb' A).1).mp ((hb' A).2.trans (hz A).2)
  exact h₁.and h₂
end
end Entropy
