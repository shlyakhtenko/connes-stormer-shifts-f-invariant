import Entropy.Matrix.MeanInformation
import Entropy.Matrix.ExchangeErrors
import Entropy.External.GaboriauLyons
namespace Entropy
open MeasureTheory Filter Topology Finset
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
local notation "D" => Finset RankTwo

theorem mean_conditional (K : Ω → D → D → ℝ) (d : Ω → D → ℝ)
    (hk : ∀ A B, Integrable (fun x => K x A B) μ)
    (hd : ∀ B, Integrable (fun x => d x B) μ)
    (ht : ∀ᵐ x ∂μ, Conditional (K x) (d x) ∧
      ∀ B, Antitone (fun A => K x A B - K x A ∅)) :
    Conditional (fun A B => ∫ x, K x A B ∂μ) (meanSite μ d) := by
  intro B
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := atTop) (F := fun A x => K x A B - K x A ∅)
    (f := fun x => d x B) (fun x => |d x B| + |K x ∅ B - K x ∅ ∅|)
    (Eventually.of_forall fun A => ((hk A B).sub (hk A ∅)).aestronglyMeasurable)
    (Eventually.of_forall fun A => ht.mono fun x hx => by
      have hu := hx.2 B (empty_subset A)
      have hl := le_of_tendsto (hx.1 B)
        ((eventually_ge_atTop A).mono fun _ h => hx.2 B h)
      rw [Real.norm_eq_abs,abs_le]
      constructor
      · linarith [neg_le_abs (d x B),abs_nonneg (K x ∅ B - K x ∅ ∅)]
      linarith [abs_nonneg (d x B),le_abs_self (K x ∅ B - K x ∅ ∅)])
    ((hd B).abs.add ((hk ∅ B).sub (hk ∅ ∅)).abs)
    (ht.mono fun _ hx => hx.1 B)
  exact h.congr (fun A => integral_sub (hk A B) (hk A ∅))

theorem pair_antitone (L : Finset (RankTwo ⊕ RankTwo) → ℝ) (hs : Submodular L) (B : D) :
    Antitone (fun A => pairEval L A B - pairEval L A ∅) ∧
    Antitone (fun A => pairEval L B A - pairEval L ∅ A) := by
  constructor
  · intro A C hac
    have hu : A.disjSum B ∪ C.disjSum (∅ : D) = C.disjSum B := by
      ext x; cases x <;> simp; exact fun h => hac h
    have hi : A.disjSum B ∩ C.disjSum (∅ : D) = A.disjSum ∅ := by
      ext x; cases x <;> simp; exact fun h => hac h
    have h := hs (A.disjSum B) (C.disjSum ∅)
    rw [hu,hi] at h
    unfold pairEval
    linarith
  intro A C hac
  have hu : B.disjSum A ∪ (∅ : D).disjSum C = B.disjSum C := by
    ext x; cases x <;> simp; exact fun h => hac h
  have hi : B.disjSum A ∩ (∅ : D).disjSum C = (∅ : D).disjSum A := by
    ext x; cases x <;> simp; exact fun h => hac h
  have h := hs (B.disjSum A) ((∅ : D).disjSum C)
  rw [hu,hi] at h
  unfold pairEval
  linarith
theorem mean_exchange_side (L : Ω → Finset (RankTwo ⊕ RankTwo) → ℝ) (c d : Ω → D → ℝ)
    (s t : ℝ) (hl : ∀ A, Integrable (fun x => L x A) μ)
    (hc : ∀ A, Integrable (fun x => c x A) μ) (hd : ∀ A, Integrable (fun x => d x A) μ)
    (hs : ∀ᵐ x ∂μ, Submodular (L x) ∧ Conditional (fun B A => pairEval (L x) A B) (c x) ∧
      Conditional (pairEval (L x)) (d x) ∧ pairEval (L x) ∅ ∅ = 0)
    (hi : ∀ g A, meanSite μ L (A.map (simultaneous g).toEmbedding) = meanSite μ L A)
    (hu : pairEval (meanSite μ L) {1} ∅ ≤ s)
    (hn : ∀ A, 0 ≤ excess (meanSite μ d) t A) :
    ExchangeSide (meanSite μ L) (meanSite μ c) (meanSite μ d) s t := by
  refine ⟨mean_submodular μ L hl (hs.mono fun _ h => h.1),hi,?_,?_,?_,hu,hn⟩
  · exact mean_conditional μ (fun x B A => pairEval (L x) A B) c
      (fun B A => hl (A.disjSum B)) hc
      (hs.mono fun x h => ⟨h.2.1,fun A => (pair_antitone (L x) h.1 A).2⟩)
  · exact mean_conditional μ (fun x => pairEval (L x)) d
      (fun A B => hl (A.disjSum B)) hd
      (hs.mono fun x h => ⟨h.2.2.1,fun B => (pair_antitone (L x) h.1 B).1⟩)
  exact (integral_congr_ae (hs.mono fun _ h => h.2.2.2)).trans (integral_zero _ _)
end
end Entropy
