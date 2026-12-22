import Entropy.Matrix.FieldReiter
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

theorem mirror_reiter {I : Type} (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (ξ : H) (hx : ξ ≠ 0) (X Y : I → H →L[ℂ] H) (supp : I → Finset G)
    (Q : (RankTwo → G) → G → H →L[ℂ] H) (hc : ∀ i a b, Commute (Q i a) (Q i b))
    (hm : ∀ a (v : (RankTwo → G) → H), Measurable v → Measurable (fun i => Q i a (v i)))
    (hchart : ∀ᵐ i ∂r.law, ∀ n, SiteChart (enlargement f i (n+1)) (localMirror X Y supp) (Q i))
    (U : G → H ≃ₗᵢ[ℂ] H)
    (hcov : ∀ᵐ i ∂r.law, ∀ s y, (U (i s)⁻¹).conjStarAlgEquiv (Q i y) =
      Q (rerootMap s i) ((i s)⁻¹ * y))
    (hv : let v := (‖ξ‖ : ℂ)⁻¹ • ξ
          ∀ g, uniformExterior f (U g v) v (fun n => awayFrom X Y supp (initialSites f n)))
    (hz : ∀ K : Finset G, localMirror X Y supp (↑K)ᶜ ξ = 0) :
    ∃ μ : ℕ → Measure RankTwo, (∀ n, IsProbabilityMeasure (μ n)) ∧
      ∀ s : RankTwo, Tendsto (fun n => discreteVariation
        ((μ n).map (fun x => s⁻¹*x)) (μ n)) atTop (nhds 0) := by
  let v := (‖ξ‖ : ℂ)⁻¹ • ξ
  have hn : ‖v‖ = 1 := by simp [v,norm_smul,norm_ne_zero_iff.mpr hx]
  refine field_reiter r e f hf h₀ v hn _ (localMirror_projection X Y supp) Q hc hm hchart
    (fun n => awayFrom X Y supp (initialSites f n)) ?_ (fun g => (U g).toContinuousLinearEquiv.toContinuousLinearMap)
    (fun g => (U g).norm_map) ?_ hv (fun K => by simp [v,hz K])
  · filter_upwards [r.rooted,r.injective,hchart] with i hi hj c
    intro n a ha z hz'
    obtain ⟨m,hm'⟩ := (enlargement_eventually f i hf hi a).exists
    exact commute_site_of_blocks (c m) _ (fun j => blocks_inside f i h₀ j m)
      (siteBlocks_infinite f i e hj) (blocks_escape f i hf) a hm'
      (initialSites f n) ((Finset.range n).finite_toSet.image f) ha z (localMirror_commute X Y supp z _ hz')
  intro s
  filter_upwards [hcov] with i h
  intro a w
  have h' := h s (i s * a)
  rw [inv_mul_cancel_left] at h'
  let u := U (i s)⁻¹
  have eq : u (Q i (i s*a) (u.symm (u w))) = Q (rerootMap s i) a (u w) :=
    DFunLike.congr_fun h' (u w)
  rw [u.symm_apply_apply] at eq
  exact eq
end
end Entropy
