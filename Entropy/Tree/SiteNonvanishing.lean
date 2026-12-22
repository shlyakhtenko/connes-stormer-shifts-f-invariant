import Entropy.Tree.Cofinite
import Entropy.Tree.SpectralSupport
import Entropy.Tree.SpectralTail
import Entropy.Tree.ProductCovariance

namespace Entropy
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableMul₂ G] [MeasurableInv G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

theorem site_nonvanishing (r : GaboriauLyonsInput G) (f : ℕ → G)
    (hf : Function.Surjective f) (ξ : H) (hx : ‖ξ‖ = 1)
    (p : Finset G → H →L[ℂ] H) (hp : ∀ K u v, ⟪p K u,v⟫_ℂ = ⟪u,p K v⟫_ℂ)
    (D : (RankTwo → G) → G → H →L[ℂ] H) (hd : ∀ i a b, Commute (D i a) (D i b))
    (hm : ∀ a (v : (RankTwo → G) → H), Measurable v → Measurable (fun i => D i a (v i)))
    (hs : ∀ᵐ i ∂r.law, ∀ a v w, ⟪D i a v,w⟫_ℂ = ⟪v,D i a w⟫_ℂ)
    (hi : ∀ᵐ i ∂r.law, ∀ a v, D i a (D i a v) = D i a v)
    (hl : ∀ᵐ i ∂r.law, ∀ n, Dense {v : H | ∃ K : Finset G,
      ∀ a ∈ enlargement f i n, a ∉ K → D i a v = 0})
    (hr : ∀ᵐ i ∂r.law, ∀ K : Finset G, ∀ z, (∀ a ∉ K, D i a z = 0) → p K z = z)
    (U : G → H → H) (hu : ∀ g v, ‖U g v‖ = ‖v‖)
    (hc : ∀ s, ∀ᵐ i ∂r.law, ∀ a v,
      U (i s)⁻¹ (D i (i s * a) v) = D (rerootMap s i) a (U (i s)⁻¹ v))
    (ha : ∀ g, ∃ T : ℕ → H →L[ℂ] H, Tendsto (fun n => T n ξ) atTop (nhds (U g ξ)) ∧
      (∀ n, ‖T n‖ ≤ 1) ∧ ∀ᵐ i ∂r.law, ∀ n, ∀ a ∉ initialSites f n, Commute (T n) (D i a)) :
    ∃ K, p K ξ ≠ 0 := by
  have he (g) : ‖U g ξ‖ = 1 := (hu g ξ).trans hx
  obtain ⟨κ,hκ,ek⟩ := projection_kernel r.law D hd hm ξ hx hs hi
  choose ν hν en using fun g => projection_kernel r.law D hd hm (U g ξ) (he g) hs hi
  apply cofinite_from_tests r f hf ξ p κ (fun g i => ν g i)
  · filter_upwards [hs,hi,ek,hl] with i si ii ki li
    exact fun n => local_support_bound (D i) (hd i) si ii (κ i) ξ ki _ (li n)
  · filter_upwards [hs,hi,ek,hr] with i si ii ki ri
    exact fun K => cofinite_support_bound (D i) (hd i) si ii (κ i) ξ ki K (p K) (hp K) (ri K)
  · intro s
    have hrp := (reroot_preserving r s).quasiMeasurePreserving
    filter_upwards [hc s,ek,hrp.ae (ae_all_iff.mpr en)] with i ci ki ni
    intro A
    have e := product_covariant (D i) (D (rerootMap s i)) (hd i) (hd _)
      (Equiv.mulLeft (i s)).toEmbedding (U (i s)⁻¹) ci A ξ
    rw [ki,ni (i s)⁻¹,← e,hu]
  intro g
  obtain ⟨T,ht,hb,hcomm⟩ := ha g
  have h₂ := adjoint_on_unit_limit T hb (he g) hx ht
  let t := fun n => ‖U g ξ - T n ξ‖ + ‖(T n).adjoint (U g ξ) - ξ‖ + 1/((n : ℝ)+1)
  have ht0 : Tendsto t atTop (nhds 0) := by
    simpa [t] using (((tendsto_const_nhds (x := U g ξ)).sub ht).norm.add
      (h₂.sub (tendsto_const_nhds (x := ξ))).norm).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => 2*t n,by simpa using ht0.const_mul (2 : ℝ),?_⟩
  filter_upwards [hs,hi,ek,en g,hcomm] with i si ii ki ni ci
  intro n
  apply spectral_tail_test (D i) (hd i) si ii (U g ξ) ξ (he g) hx _ _ ni ki _ (T n) (ci n)
  · unfold t
    positivity
  · unfold t
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  unfold t
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)

end
end Entropy
