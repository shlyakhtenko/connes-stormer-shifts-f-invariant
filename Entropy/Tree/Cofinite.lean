import Entropy.Tree.DefectSupport
import Entropy.Tree.TailBound
import Entropy.Tree.StripReiter

namespace Entropy
open MeasureTheory ProbabilityTheory Filter
noncomputable section
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableMul₂ G] [MeasurableInv G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem cofinite_from_tests (r : GaboriauLyonsInput G) (f : ℕ → G)
    (hf : Function.Surjective f) (ξ : H)
    (p : Finset G → H →L[ℂ] H)
    (κ : Kernel (RankTwo → G) (Set G)) [IsMarkovKernel κ]
    (ν : G → (RankTwo → G) → Measure (Set G))
    (hl : ∀ᵐ i ∂r.law, ∀ n, (⨅ K : Finset G, ⨆ F : Finset G,
      κ i (defectHit (enlargement f i n) K F)) = 0)
    (hp : ∀ᵐ i ∂r.law, ∀ K : Finset G, (⨅ F : Finset G,
      κ i (defectHit Set.univ K F)ᶜ) ≤ ENNReal.ofReal (‖p K ξ‖ ^ 2))
    (hc : ∀ s, ∀ᵐ i ∂r.law, ∀ A : Finset G,
      κ i (inclusionEvent (A.map (Equiv.mulLeft (i s)).toEmbedding)) =
      ν (i s)⁻¹ (rerootMap s i) (inclusionEvent A))
    (ht : ∀ g, ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ᵐ i ∂r.law, ∀ n, tailTests (initialSites f n) (ν g i) (κ i) (ε n)) :
    ∃ K, p K ξ ≠ 0 := by
  classical
  letI : MeasurableSpace RankTwo := ⊤
  letI : MeasurableSingletonClass RankTwo := ⟨fun _ => trivial⟩
  by_contra! hz
  have hs : ∀ᵐ i ∂r.law, ∀ᵐ S ∂κ i, S.Infinite ∧ ∀ n, (S ∩ enlargement f i n).Finite := by
    filter_upwards [hl,hp] with i hi hj
    have hinf := defects_infinite (κ i) (fun K => by
      apply nonpos_iff_eq_zero.mp
      simpa [hz K] using hj K)
    exact hinf.and (ae_all_iff.mpr fun n => defects_finite_on (κ i) _ (hi n))
  obtain ⟨μ,hμ,hv⟩ := strip_reiter r f hf κ ν hs hc ht
  exact no_rank_two_reiter μ hv

theorem cofinite_nonvanishing (r : GaboriauLyonsInput G) (f : ℕ → G)
    (hf : Function.Surjective f) (ξ : H) (hx : ‖ξ‖ = 1)
    (p : Finset G → H →L[ℂ] H)
    (κ : Kernel (RankTwo → G) (Set G)) [IsMarkovKernel κ]
    (ν : G → (RankTwo → G) → Measure (Set G))
    (hl : ∀ᵐ i ∂r.law, ∀ n, (⨅ K : Finset G, ⨆ F : Finset G,
      κ i (defectHit (enlargement f i n) K F)) = 0)
    (hp : ∀ᵐ i ∂r.law, ∀ K : Finset G, (⨅ F : Finset G,
      κ i (defectHit Set.univ K F)ᶜ) ≤ ENNReal.ofReal (‖p K ξ‖ ^ 2))
    (hc : ∀ s, ∀ᵐ i ∂r.law, ∀ A : Finset G,
      κ i (inclusionEvent (A.map (Equiv.mulLeft (i s)).toEmbedding)) =
      ν (i s)⁻¹ (rerootMap s i) (inclusionEvent A))
    (ha : ∀ g, ∃ (η : H) (T : ℕ → H →L[ℂ] H), ‖η‖ = 1 ∧
      Tendsto (fun n => T n ξ) atTop (nhds η) ∧ (∀ n, ‖T n‖ ≤ 1) ∧
      ∀ᵐ i ∂r.law, ∀ n, tailCalculus (initialSites f n) (ν g i) (κ i) η ξ (T n)) :
    ∃ K, p K ξ ≠ 0 := by
  apply cofinite_from_tests r f hf ξ p κ ν hl hp hc
  intro g
  obtain ⟨η,T,he,ht,hb,hcal⟩ := ha g
  exact uniform_tail_bound r.law (initialSites f) (ν g) (fun i => κ i) T he hx ht hb hcal

end
end Entropy
