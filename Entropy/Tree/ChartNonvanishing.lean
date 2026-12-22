import Entropy.Tree.ChartCofinite
import Entropy.Tree.SiteNonvanishing

namespace Entropy
open MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableMul₂ G] [MeasurableInv G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem chart_nonvanishing (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (ξ : H) (hx : ‖ξ‖ = 1) (p : Set G → H →L[ℂ] H) (hp : LocalProjection p)
    (U : G → H →L[ℂ] H) (hu : ∀ g v, ‖U g v‖ = ‖v‖)
    (hc : ∀ g A v, U g (p A v) = p ((Equiv.mulLeft g) '' A) (U g v))
    (T : G → ℕ → H →L[ℂ] H) (ht : ∀ g, Tendsto (fun n => T g n ξ) atTop (nhds (U g ξ)))
    (hb : ∀ g n, ‖T g n‖ ≤ 1)
    (h : ∀ᵐ i ∂r.law, ∀ n, ∃ Q, SiteChart (enlargement f i (n+1)) p Q ∧
      ∀ y ∈ enlargement f i (n+1), ∀ g, ∀ k ≤ n, y ∉ initialSites f k → Commute (T g k) (Q y)) :
    ∃ K : Finset G, p (↑K)ᶜ ξ ≠ 0 := by
  let L := fun (n : ℕ) (y : G) (P : H →L[ℂ] H) =>
    ∀ g, ∀ k ≤ n, y ∉ initialSites f k → Commute (T g k) P
  obtain ⟨Q,hQ,hm,hcQ⟩ := site_field r f hf h₀ e p (hp.measurable f hf) L h
  let D := fun i a => 1 - Q i a
  apply site_nonvanishing r f hf ξ hx (fun K => p (↑K)ᶜ) (fun K => hp.symm _)
    D (fun i => complement_commute (Q i) (hQ i)) _ _ _ _ _ (fun g v => U g v) hu
  · intro s
    filter_upwards [r.rooted,r.injective,hcQ,(reroot_preserving r s).quasiMeasurePreserving.ae hcQ]
      with i hi hj ci cj
    intro a v
    have hcov := reroot_site f i e hf h₀ hi hj s ci.1 cj.1 (U (i s)⁻¹)
      (U (i s)⁻¹).continuous (hc _) a v
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub,hcov]
  · intro g
    refine ⟨T g,ht g,hb g,?_⟩
    filter_upwards [r.rooted,hcQ] with i hi ci
    intro n a ha
    obtain ⟨m,hm',hn⟩ := ((enlargement_eventually f i hf hi a).and (eventually_ge_atTop n)).exists
    exact (Commute.one_right _).sub_right (ci.2 m a hm' g n hn ha)
  · intro a v hv
    exact hv.sub (hm a v hv)
  · filter_upwards [r.rooted,hcQ] with i hi ci
    intro a v w
    obtain ⟨n,hn⟩ := (enlargement_eventually f i hf hi a).exists
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_left,
      inner_sub_right,(ci.1 n).symm a hn]
  · filter_upwards [r.rooted,hcQ] with i hi ci
    intro a v
    obtain ⟨n,hn⟩ := (enlargement_eventually f i hf hi a).exists
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub,
      (ci.1 n).idem a hn,sub_self,sub_zero]
  · filter_upwards [hcQ] with i ci
    intro n
    apply (ci.1 n).dense.mono
    rintro v ⟨K,hK⟩
    refine ⟨K,fun a ha hk => ?_⟩
    have h' := hK a (enlargement_mono f i (Nat.le_succ n) ha) hk
    simp [D,h']
  filter_upwards [r.rooted,r.injective,hcQ] with i hi hj ci
  intro K z hz
  apply chart_cofinite e f hf h₀ i hi hj hp ci.1 K z
  intro a ha
  exact (sub_eq_zero.mp (show z - Q i a z = 0 from hz a ha)).symm

end
end Entropy
