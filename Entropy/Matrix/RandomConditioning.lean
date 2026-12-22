import Entropy.Matrix.RandomExhaustion
namespace Entropy
open VonNeumannAlgebra Filter Topology MeasureTheory
noncomputable section
set_option maxHeartbeats 900000
variable {G Ω H : Type} [DecidableEq G] [Countable G] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (W : G → VonNeumannAlgebra H) (C : Finset G → VonNeumannAlgebra H → ℝ)
  (laws : SiteEntropyLaws W C) (N : Ω → VonNeumannAlgebra H) (V : Ω → Set G)

def SiteMeasurable : Prop :=
  ∀ A : Ω → Finset G, (∀ x, Measurable (fun i => x ∈ A i)) → (∀ i, ↑(A i) ⊆ V i) →
    Measurable (fun i => C (A i) (N i))

omit [DecidableEq G] in
theorem measurable_bot_sites : SiteMeasurable C (fun _ => ⊥) V := by
  intro A ha _
  exact measurable_random_test A ha (fun _ F => C F ⊥) (fun _ => measurable_const)

include laws in
theorem measurable_adjoin_sites (hm : SiteMeasurable C N V)
    (hn : ∀ i, N i ≤ (sitesJoin W (V i)).commutant)
    (A : Ω → Finset G) (ha : ∀ x, Measurable (fun i => x ∈ A i))
    (hA : ∀ i, ↑(A i) ⊆ V i) (U : Ω → Set G) (hu : ∀ x, Measurable (fun i => x ∈ U i))
    (hU : ∀ i, U i ⊆ V i) (hd : ∀ i, Disjoint (↑(A i) : Set G) (U i)) :
    Measurable (fun i => C (A i) (N i ⊔ sitesJoin W (U i))) := by
  classical
  let B := fun (F : Finset G) (i : Ω) => F.filter (· ∈ U i)
  have hb (F : Finset G) (x : G) : Measurable (fun i => x ∈ B F i) := by
    simp only [B,Finset.mem_filter]
    exact measurable_const.and (hu x)
  have hB (F : Finset G) (i : Ω) : ↑(B F i) ⊆ U i := fun _ h => (Finset.mem_filter.mp h).2
  have hc (i : Ω) : N i ≤ (sitesJoin W (A i)).commutant :=
    (hn i).trans (vn_commute_mono (sitesJoin_mono W (hA i)))
  apply measurable_of_tendsto_metrizable' (f := fun F i =>
    C (A i) (N i ⊔ sitesJoin W (B F i))) atTop
  · intro F
    have hy (i : Ω) : ↑(A i ∪ B F i) ⊆ V i := by
      rw [Finset.coe_union]
      exact Set.union_subset (hA i) ((hB F i).trans (hU i))
    have he (i : Ω) : C (A i) (N i ⊔ sitesJoin W (B F i)) =
        C (A i ∪ B F i) (N i) - C (B F i) (N i) := by
      rw [laws.chain _ _ _ trivial (Finset.disjoint_coe.mp ((hd i).mono_right (hB F i)))
        ((hn i).trans (vn_commute_mono (sitesJoin_mono W (hy i)))),add_sub_cancel_left]
    simp_rw [he]
    exact (hm _ (fun x => by simp only [Finset.mem_union]; exact (ha x).or (hb F x)) hy).sub
      (hm _ (hb F) (fun i => (hB F i).trans (hU i)))
  apply tendsto_pi_nhds.mpr
  intro i
  exact site_filter_limit W C laws (N i) (A i) (U i)
    (sup_le (hc i) (sitesJoin_commute W laws.commute (hd i).symm))

include laws in
theorem measurable_complement_sites (hm : SiteMeasurable C N V)
    (hn : ∀ i, N i ≤ (sitesJoin W (V i)).commutant)
    (hv : ∀ x, Measurable (fun i => x ∈ V i)) :
    SiteMeasurable C (fun i => (N i ⊔ sitesJoin W (V i)).commutant) V := by
  intro A ha hA
  let U := fun i => V i \ (↑(A i) : Set G)
  have ht := measurable_adjoin_sites W C laws N V hm hn A ha hA U
    (fun x => (hv x).and (ha x).not) (fun _ => Set.diff_subset)
    (fun _ => Set.disjoint_left.mpr fun _ hx h => h.2 hx)
  have he (i : Ω) : C (A i) (N i ⊔ sitesJoin W (V i)).commutant =
      -C (A i) (N i ⊔ sitesJoin W (U i)) := by
    have hj := laws.dual (A i) (N i ⊔ sitesJoin W (U i))
      (sup_le ((hn i).trans (vn_commute_mono (sitesJoin_mono W (hA i))))
        (sitesJoin_commute W laws.commute (Set.disjoint_left.mpr fun _ h hx => h.2 hx)))
    rw [sup_assoc,← sitesJoin_union,show U i ∪ ↑(A i) = V i from Set.diff_union_of_subset (hA i)] at hj
    linarith
  simp_rw [he]
  exact ht.neg
end
end Entropy
