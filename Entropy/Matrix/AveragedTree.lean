import Entropy.Matrix.SiteSizeBound
import Entropy.Matrix.MeanTree

namespace Entropy
open VonNeumannAlgebra MeasureTheory FreeGroup
noncomputable section
set_option maxHeartbeats 1100000
variable {H Ω ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (v : H) (hv : ‖v‖ = 1)
  (W : Ω → FreeGroup ι → VonNeumannAlgebra H) (P Q : Ω → VonNeumannAlgebra H) (k : ℕ)

def randomSite (x : Ω) (A : Finset (FreeGroup ι)) := siteConditional v (W x) A (P x)

include hv in
theorem averaged_tree
    (hs : ∀ᵐ x ∂μ, (∀ i, matrixSizeLE k (W x i)) ∧
      (∀ i j, i ≠ j → W x i ≤ (W x j).commutant) ∧
      P x = (Q x ⊔ sitesJoin (W x) Set.univ).commutant ∧
      Q x = (P x ⊔ sitesJoin (W x) Set.univ).commutant)
    (hp : ∀ A, Measurable (fun x => randomSite v W P x A))
    (hq : ∀ A, Measurable (fun x => randomSite v W Q x A))
    (hi : ∀ g A, meanSite μ (randomSite v W P) (leftSet g A) = meanSite μ (randomSite v W P) A)
    (hj : ∀ g A, meanSite μ (randomSite v W Q) (leftSet g A) = meanSite μ (randomSite v W Q) A) :
    let a := meanSite μ (randomSite v W P)
    let b := meanSite μ (randomSite v W Q)
    (∀ r, 0 ≤ F shift (fun A => a A + b A) (ball ι r)) ∧
      f a ≠ ⊥ ∧ f b ≠ ⊥ ∧ 0 ≤ f a + f b := by
  refine mean_complementary_tree μ _ _ ?_ ?_ ?_ hi hj
  · intro A
    refine Integrable.mono' (integrable_const ((A.card : ℝ) * Real.log k))
      (hp A).aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    exact site_size_bound v hv (W x) k hx.1 hx.2.1 (P x)
      (complementary_commutes _ _ _ hx.2.2.1) A
  · intro A
    refine Integrable.mono' (integrable_const ((A.card : ℝ) * Real.log k))
      (hq A).aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    exact site_size_bound v hv (W x) k hx.1 hx.2.1 (Q x)
      (complementary_commutes _ _ _ hx.2.2.2) A
  filter_upwards [hs] with x hx
  obtain ⟨hw,hc,hP,hQ⟩ := hx
  have laws := general_site_laws v hv (W x) (fun i => size_le_factor (hw i)) hc
  exact ⟨conditioned_submodular _ _ laws _ (complementary_commutes _ _ _ hP) trivial,
    conditioned_submodular _ _ laws _ (complementary_commutes _ _ _ hQ) trivial,
    laws.empty _,laws.empty _,complementary_mass _ _ laws _ _ hP hQ trivial,
    complementary_mass _ _ laws _ _ hQ hP trivial,
    complementary_weak _ _ laws _ _ hP hQ trivial trivial⟩
end
end Entropy
