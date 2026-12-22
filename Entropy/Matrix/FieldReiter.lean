import Entropy.Matrix.UniformExterior
import Entropy.Matrix.SiteSpectralSupport
namespace Entropy
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableMul₂ G] [MeasurableInv G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo]

theorem field_reiter (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (ξ : H) (hx : ‖ξ‖ = 1) (p : Set G → H →L[ℂ] H) (hp : LocalProjection p)
    (Q : (RankTwo → G) → G → H →L[ℂ] H) (hc : ∀ i a b, Commute (Q i a) (Q i b))
    (hm : ∀ a (v : (RankTwo → G) → H), Measurable v → Measurable (fun i => Q i a (v i)))
    (hchart : ∀ᵐ i ∂r.law, ∀ n, SiteChart (enlargement f i (n+1)) p (Q i))
    (localOp : ℕ → (H →L[ℂ] H) → Prop)
    (hl : ∀ᵐ i ∂r.law, ∀ n, ∀ a ∉ initialSites f n, ∀ z, localOp n z → Commute z (Q i a))
    (U : G → H →L[ℂ] H) (hu : ∀ g v, ‖U g v‖ = ‖v‖)
    (hcov : ∀ s, ∀ᵐ i ∂r.law, ∀ a v,
      U (i s)⁻¹ (Q i (i s * a) v) = Q (rerootMap s i) a (U (i s)⁻¹ v))
    (hv : ∀ g, uniformExterior f (U g ξ) ξ localOp)
    (hz : ∀ K : Finset G, p (↑K)ᶜ ξ = 0) :
    ∃ μ : ℕ → Measure RankTwo, (∀ n, IsProbabilityMeasure (μ n)) ∧
      ∀ s : RankTwo, Tendsto (fun n => discreteVariation
        ((μ n).map (fun x => s⁻¹*x)) (μ n)) atTop (nhds 0) := by
  let D := fun i a => 1 - Q i a
  have hd := fun i => complement_commute (Q i) (hc i)
  have hm' (a) (v : (RankTwo → G) → H) (h : Measurable v) :
      Measurable (fun i => D i a (v i)) := h.sub (hm a v h)
  have hs : ∀ᵐ i ∂r.law, ∀ a v w, ⟪D i a v,w⟫_ℂ = ⟪v,D i a w⟫_ℂ := by
    filter_upwards [r.rooted,hchart] with i hi ci
    intro a v w
    obtain ⟨n,hn⟩ := (enlargement_eventually f i hf hi a).exists
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_left,
      inner_sub_right,(ci n).symm a hn]
  have hi : ∀ᵐ i ∂r.law, ∀ a v, D i a (D i a v) = D i a v := by
    filter_upwards [r.rooted,hchart] with i hi ci
    intro a v
    obtain ⟨n,hn⟩ := (enlargement_eventually f i hf hi a).exists
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub,
      (ci n).idem a hn,sub_self,sub_zero]
  have he (g) : ‖U g ξ‖ = 1 := (hu g ξ).trans hx
  obtain ⟨κ,hκ,ek⟩ := projection_kernel r.law D hd hm' ξ hx hs hi
  choose ν hν en using fun g => projection_kernel r.law D hd hm' (U g ξ) (he g) hs hi
  apply strip_reiter r f hf κ (fun g i => ν g i)
  · filter_upwards [r.rooted,r.injective,hchart,ek] with i h₁ h₂ c hi'
    obtain ⟨μ,hμ,ha,hb,hd'⟩ := site_spectral_support e f hf h₀ i h₁ h₂ p hp (Q i) (hc i) c ξ hx
    have eq : κ i = μ := inclusion_ext fun A => (hi' A).trans (ha A).symm
    rw [eq]
    exact (hd' hz).and hb
  · intro s
    have hrp := (reroot_preserving r s).quasiMeasurePreserving
    filter_upwards [hcov s,ek,hrp.ae (ae_all_iff.mpr en)] with i ci ki ni
    intro A
    have h (a v) : U (i s)⁻¹ (D i (i s * a) v) = D (rerootMap s i) a (U (i s)⁻¹ v) := by
      simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub,ci]
    have h' := product_covariant (D i) (D (rerootMap s i)) (hd i) (hd _)
      (Equiv.mulLeft (i s)).toEmbedding (U (i s)⁻¹) h A ξ
    rw [ki,ni (i s)⁻¹,← h',hu]
  intro g
  obtain ⟨ε,hε,ht⟩ := hv g
  refine ⟨ε,hε,?_⟩
  filter_upwards [hs,hi,hl,en g,ek] with i si ii li ni ki
  exact ht (D i) (hd i) si ii (fun n a ha z hz' =>
    (Commute.one_right z).sub_right (li n a ha z hz')) _ _ ni ki
end
end Entropy
