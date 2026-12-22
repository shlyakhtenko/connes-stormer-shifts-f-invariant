import Entropy.Matrix.RandomConditioning

namespace Entropy
open VonNeumannAlgebra MeasureTheory
noncomputable section
set_option maxHeartbeats 800000
variable {G Ω H : Type} [DecidableEq G] [Countable G] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (W : G → VonNeumannAlgebra H) (C : Finset G → VonNeumannAlgebra H → ℝ)
  (laws : SiteEntropyLaws W C)

def MeasurableSide (V : Ω → Set G) (N : Ω → VonNeumannAlgebra H) : Prop :=
  SiteMeasurable C N V ∧ ∀ (A : Ω → Finset G) (U : Ω → Set G),
    (∀ x, Measurable (fun i => x ∈ A i)) → (∀ x, Measurable (fun i => x ∈ U i)) →
    (∀ i, ↑(A i) ⊆ V i) → (∀ i, U i ⊆ V i) →
    (∀ i, Disjoint (↑(A i) : Set G) (U i)) →
    Measurable (fun i => C (A i) (N i ⊔ sitesJoin W (U i)))

include laws in
theorem measurable_two_sides (V T : Ω → Set G)
    (hv : ∀ x, Measurable (fun i => x ∈ V i))
    (ht : ∀ x, Measurable (fun i => x ∈ T i)) (hs : ∀ i, V i ⊆ T i) :
    let Q := fun i => (sitesJoin W (T i)).commutant
    let P := fun i => (Q i ⊔ sitesJoin W (V i)).commutant
    MeasurableSide W C V Q ∧ MeasurableSide W C V P := by
  intro Q P
  have hq : SiteMeasurable C Q T := by
    simpa only [Q,bot_sup_eq] using measurable_complement_sites W C laws (fun _ => ⊥) T
      (measurable_bot_sites C T) (fun _ => bot_le) ht
  have hq' : SiteMeasurable C Q V :=
    fun A ha hA => hq A ha (fun i => (hA i).trans (hs i))
  have hn (i) : Q i ≤ (sitesJoin W (V i)).commutant := vn_commute_mono (sitesJoin_mono W (hs i))
  have hp : SiteMeasurable C P V := measurable_complement_sites W C laws Q V hq' hn hv
  exact ⟨⟨hq',fun A U ha hu hA hU hd =>
    measurable_adjoin_sites W C laws Q V hq' hn A ha hA U hu hU hd⟩,
    ⟨hp,fun A U ha hu hA hU hd =>
    measurable_adjoin_sites W C laws P V hp (fun _ => vn_commute_mono le_sup_right)
      A ha hA U hu hU hd⟩⟩

include laws in
omit [Countable G] in
theorem complementary_cut (V T : Set G) (hs : V ⊆ T) :
    let Q := (sitesJoin W T).commutant
    let P := (Q ⊔ sitesJoin W V).commutant
    Q = (P ⊔ sitesJoin W V).commutant := by
  intro Q P
  have hp : sitesJoin W (T \ V) ≤ P := by
    apply vn_commute_flip
    apply sup_le
    · exact vn_commute_mono (sitesJoin_mono W Set.diff_subset)
    exact sitesJoin_commute W laws.commute
      (Set.disjoint_left.mpr fun _ hx h => h.2 hx)
  apply le_antisymm
  · apply vn_commute_flip
    exact sup_le (vn_commute_mono le_sup_left)
      (by unfold Q; rw [commutant_commutant]; exact sitesJoin_mono W hs)
  apply vn_commute_mono
  calc
    sitesJoin W T = sitesJoin W (T \ V) ⊔ sitesJoin W V := by
      rw [← sitesJoin_union,Set.diff_union_of_subset hs]
    _ ≤ P ⊔ sitesJoin W V := sup_le_sup hp le_rfl
end
end Entropy
