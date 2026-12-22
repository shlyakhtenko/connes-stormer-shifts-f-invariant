import Entropy.Tree.CompatibleSites

namespace Entropy
open MeasureTheory Filter
noncomputable section
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace H] [BorelSpace H]

theorem site_field (r : GaboriauLyonsInput G) (f : ℕ → G)
    (hf : Function.Surjective f) (h₀ : f 0 = 1) (e : ℕ ↪ RankTwo)
    (p : Set G → H →L[ℂ] H)
    (hp : Measurable (fun z : Set G × H => p z.1 z.2))
    (L : ℕ → G → (H →L[ℂ] H) → Prop)
    (h : ∀ᵐ i ∂r.law, ∀ n, ∃ Q, SiteChart (enlargement f i (n+1)) p Q ∧
      ∀ y ∈ enlargement f i (n+1), L n y (Q y)) :
    ∃ Q : (RankTwo → G) → G → H →L[ℂ] H,
      (∀ i x y, Commute (Q i x) (Q i y)) ∧
      (∀ a (v : (RankTwo → G) → H), Measurable v → Measurable (fun i => Q i a (v i))) ∧
      ∀ᵐ i ∂r.law, (∀ n, SiteChart (enlargement f i (n+1)) p (Q i)) ∧
        ∀ n, ∀ y ∈ enlargement f i (n+1), L n y (Q i y) := by
  classical
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (r.rooted.and (r.injective.and h)))
  let P := fun (i : RankTwo → G) a j => if i ∈ N then (0 : H →L[ℂ] H)
    else p (insert a (siteBlocks f i j))
  have hall (i : RankTwo → G) : ∃ Q : G → H →L[ℂ] H,
      (∀ x y, Commute (Q x) (Q y)) ∧
      (∀ (a : G) (v : H), Tendsto (fun j => P i a j v) atTop (nhds (Q a v))) ∧
      (i ∉ N → (∀ n, SiteChart (enlargement f i (n+1)) p Q) ∧
        ∀ n, ∀ y ∈ enlargement f i (n+1), L n y (Q y)) := by
    by_cases hi : i ∈ N
    · refine ⟨fun _ => 0,fun _ _ => Commute.refl _,?_,fun hn => (hn hi).elim⟩
      intro a v
      simp [P,hi]
    have hg := not_not.mp (mt (fun hn => hN (a := i) hn) hi)
    obtain ⟨Q,hQ,hL,hc,ht⟩ := compatible_sites f i e hf h₀ hg.1 hg.2.1 L hg.2.2
    exact ⟨Q,hc,by simpa [P,hi] using ht,fun _ => ⟨hQ,hL⟩⟩
  choose Q hc ht he using hall
  refine ⟨Q,hc,?_,?_⟩
  · intro a v hv
    apply measurable_of_tendsto_metrizable (f := fun j i => P i a j (v i))
    · intro j
      have hb : Measurable (fun i => insert a (siteBlocks f i j)) := by
        apply measurable_set_iff.mpr
        intro x
        change Measurable (fun i => x = a ∨ x ∈ siteBlocks f i j)
        exact measurable_const.or (measurable_set_iff.mp (measurable_siteBlocks f j) x)
      have hm := hp.comp (hb.prodMk hv)
      have eq : (fun i => P i a j (v i)) =
          fun i => if i ∈ N then (0 : H) else p (insert a (siteBlocks f i j)) (v i) := by
        funext i
        by_cases hi : i ∈ N <;> simp [P,hi]
      rw [eq]
      exact Measurable.ite (p := fun i => i ∈ N) hNm measurable_const hm
    exact tendsto_pi_nhds.mpr fun i => ht i a (v i)
  filter_upwards [ae_iff.mpr (show r.law {i | ¬i ∉ N} = 0 by simpa using hN0)] with i hi
  exact he i hi

end
end Entropy
