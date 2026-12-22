import Entropy.Matrix.NameLaw

namespace Entropy
open MeasureTheory MeasurableSpace
noncomputable section
set_option maxHeartbeats 950000
attribute [local instance] labelShift
variable {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

omit [DecidableEq ι] [DecidableEq I] in
theorem names_generate (ι : Type) :
    (MeasurableSpace.pi : MeasurableSpace (FreeGroup ι → I)) =
    generateFrom (wordEvents (fun g (x : FreeGroup ι → I) => x g)) := by
  apply le_antisymm
  · rw [words_generate]
    let m := generateFrom (coordinateEvents (fun g (x : FreeGroup ι → I) => x g))
    have hm : @Measurable _ _ m MeasurableSpace.pi (id : (FreeGroup ι → I) → (FreeGroup ι → I)) := by
      apply measurable_pi_iff.mpr
      intro g t _
      have he : (fun x : FreeGroup ι → I => id x g) ⁻¹' t =
          ⋃ k : t, {x : FreeGroup ι → I | x g = k.val} := by ext; simp
      rw [he]
      exact MeasurableSet.iUnion fun k => measurableSet_generateFrom ⟨g,k.val,rfl⟩
    exact fun _ hs => hm hs
  apply generateFrom_le
  rintro _ ⟨A,w,rfl⟩
  exact name_measurable A w

omit [DecidableEq ι] [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem name_translate (g : FreeGroup ι) (A : Finset (FreeGroup ι)) (w : Config A I) :
    (fun x : FreeGroup ι → I => g • x) ⁻¹' nameEvent A w =
      nameEvent (A.map (Equiv.mulLeft g⁻¹).toEmbedding) (mapConfig (Equiv.mulLeft g⁻¹) A w) := by
  ext x
  let e := Equiv.mulLeft g⁻¹
  change (∀ i : A, x (g⁻¹ * i.val) = w i) ↔ ∀ j : A.map e.toEmbedding, x j = mapConfig e A w j
  rw [← (mapSite e A).forall_congr_right]
  apply forall_congr'
  intro i
  change _ ↔ x (g⁻¹ * i.val) = w ((mapSite e A).symm (mapSite e A i))
  rw [Equiv.symm_apply_apply]

omit [DecidableEq ι] [DecidableEq I] in
theorem name_preserving (μ : Measure (FreeGroup ι → I)) [IsProbabilityMeasure μ]
    (h : ∀ g : FreeGroup ι, ∀ A w, μ (nameEvent (A.map (Equiv.mulLeft g).toEmbedding)
      (mapConfig (Equiv.mulLeft g) A w)) = μ (nameEvent A w)) (g : FreeGroup ι) :
    MeasurePreserving (fun x : FreeGroup ι → I => g • x) μ μ := by
  have hm : Measurable (fun x : FreeGroup ι → I => g • x) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (g⁻¹ * i))
  refine ⟨hm,?_⟩
  apply ext_of_generate_finite _ (names_generate ι) (words_pi _)
  · rintro _ ⟨A,w,rfl⟩
    change μ.map _ (nameEvent A w) = μ (nameEvent A w)
    rw [Measure.map_apply hm (name_measurable A w),name_translate,h]
  rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ]

end
end Entropy
