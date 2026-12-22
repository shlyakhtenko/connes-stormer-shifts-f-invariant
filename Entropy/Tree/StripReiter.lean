import Entropy.Tree.StripContraction
import Entropy.Tree.Inclusion

namespace Entropy
open MeasureTheory ProbabilityTheory Filter
noncomputable section
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo]

def initialSites (f : ℕ → G) (n : ℕ) := f '' (↑(Finset.range n) : Set ℕ)

theorem strip_reiter (r : GaboriauLyonsInput G) (f : ℕ → G) (hf : Function.Surjective f)
    (κ : Kernel (RankTwo → G) (Set G)) [IsMarkovKernel κ]
    (ν : G → (RankTwo → G) → Measure (Set G))
    (hs : ∀ᵐ i ∂r.law, ∀ᵐ S ∂κ i, S.Infinite ∧ ∀ n, (S ∩ enlargement f i n).Finite)
    (hc : ∀ s, ∀ᵐ i ∂r.law, ∀ A : Finset G,
      κ i (inclusionEvent (A.map (Equiv.mulLeft (i s)).toEmbedding)) =
      ν (i s)⁻¹ (rerootMap s i) (inclusionEvent A))
    (ht : ∀ g, ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ᵐ i ∂r.law, ∀ n, tailTests (initialSites f n) (ν g i) (κ i) (ε n)) :
    ∃ μ : ℕ → Measure RankTwo, (∀ n, IsProbabilityMeasure (μ n)) ∧
      ∀ s : RankTwo, Tendsto (fun n => discreteVariation
        ((μ n).map (fun x => s⁻¹*x)) (μ n)) atTop (nhds 0) := by
  choose ε hε hb using ht
  let P := fun n i => stripAverage f n i (κ i)
  have hp : ∀ n, ∀ᵐ i ∂r.law, IsProbabilityMeasure (P n i) := by
    intro n
    filter_upwards [r.rooted,r.injective,hs] with i hi hinj hiS
    exact strip_average_probability f n i (κ i) hi hinj hf hiS
  refine ⟨fun n => r.law.bind (P n),reroot_reiter r P
    (fun n => strip_average_measurable f n κ) hp ?_⟩
  intro s
  have ha := (reroot_preserving r s).quasiMeasurePreserving
  filter_upwards [hc s,ae_all_iff.mpr hp,ha.ae (ae_all_iff.mpr hp),
    ha.ae (ae_all_iff.mpr hb)] with i hi hpi hpj hj
  apply squeeze_zero (fun n => tsum_nonneg fun _ => abs_nonneg _)
    _ (show Tendsto (fun n => 2 * ε (i s)⁻¹ n) atTop (nhds 0) by
      simpa using (hε (i s)⁻¹).const_mul (2 : ℝ))
  intro n
  letI := hpi n
  have hmap : IsProbabilityMeasure ((P n i).map (fun x => s⁻¹*x)) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have e : (P n i).map (fun x => s⁻¹*x) =
      stripAverage f n (rerootMap s i) (ν (i s)⁻¹ (rerootMap s i)) := by
    rw [show P n i = stripAverage f n i (κ i) from rfl,
      strip_average_covariant,reroot_spectral_law i s hi]
  rw [e] at hmap ⊢
  have hp' : IsProbabilityMeasure (stripAverage f n (rerootMap s i) (κ (rerootMap s i))) := hpj n
  apply strip_contraction f n (rerootMap s i) _ (hj (i s)⁻¹ n)
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,Finset.mem_range.mp hj,1,by rw [reroot_root,one_mul]⟩

end
end Entropy
