import Entropy.Matrix.GeneralSites
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

namespace Entropy
open VonNeumannAlgebra Filter Topology MeasureTheory
noncomputable section
set_option maxHeartbeats 800000
variable {G Ω H : Type} [DecidableEq G] [Countable G] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [DecidableEq G] in
theorem measurable_random_test (B : Ω → Finset G) (hb : ∀ x, Measurable (fun i => x ∈ B i))
    (a : Ω → Finset G → ℝ) (ha : ∀ F, Measurable (fun i => a i F)) :
    Measurable (fun i => a i (B i)) := by
  intro S hs
  have he : (fun i => a i (B i)) ⁻¹' S =
      {i | ∃ F : Finset G, a i F ∈ S ∧ ∀ x, x ∈ B i ↔ x ∈ F} := by
    ext i
    constructor
    · intro h
      exact ⟨B i,h,fun _ => Iff.rfl⟩
    rintro ⟨F,h,e⟩
    change a i (B i) ∈ S
    rwa [Finset.ext e]
  rw [he]
  apply measurableSet_setOf.mpr
  exact Measurable.exists fun F => (measurableSet_setOf.mp (ha F hs)).and
    (Measurable.forall fun x => (hb x).iff measurable_const)

variable (W : G → VonNeumannAlgebra H) (C : Finset G → VonNeumannAlgebra H → ℝ)
    (laws : SiteEntropyLaws W C)

include laws in
omit [Countable G] in
theorem site_filter_limit (N : VonNeumannAlgebra H) (A : Finset G) (U : Set G)
    (hn : N ⊔ sitesJoin W U ≤ (sitesJoin W A).commutant) [DecidablePred (· ∈ U)] :
    Tendsto (fun F : Finset G => C A (N ⊔ sitesJoin W (F.filter (· ∈ U))))
      atTop (𝓝 (C A (N ⊔ sitesJoin W U))) := by
  let d := fun F : Finset G => N ⊔ sitesJoin W (F.filter (· ∈ U))
  have hm : Monotone d := fun _ _ h => sup_le_sup le_rfl
    (sitesJoin_mono W (Finset.coe_subset.mpr (Finset.filter_subset_filter _ h)))
  have he : sSup (Set.range d) = N ⊔ sitesJoin W U := by
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨F,rfl⟩
      exact sup_le_sup le_rfl (sitesJoin_mono W fun _ hx => (Finset.mem_filter.mp hx).2)
    rw [← sitesJoin_directed W N U]
    apply sSup_le
    rintro _ ⟨⟨F,hF⟩,rfl⟩
    have e : F.filter (· ∈ U) = F := Finset.filter_true_of_mem fun x hx => hF hx
    exact le_sSup (show N ⊔ sitesJoin W F ∈ Set.range d from ⟨F,by simp only [d,e]⟩)
  have hl : sSup (Set.range d) ≤ (sitesJoin W A).commutant := he.symm ▸ hn
  have ht := laws.exhaustion A _ (Set.range_nonempty d) hm.directed_le.directedOn_range hl
  rw [he,← Set.range_comp] at ht
  apply tendsto_atTop_isGLB _ ht
  exact fun F K h => laws.antitone A _ _ (hm h) ((le_sSup (Set.mem_range_self K)).trans hl)
end
end Entropy
