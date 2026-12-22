import Entropy.Matrix.Bernoulli
import Mathlib.Probability.ProductMeasure

namespace Entropy
open MeasureTheory MeasurableSpace
variable {ι K : Type} [DecidableEq ι] [Fintype ι] [Fintype K] [DecidableEq K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K] (ν : Measure K) [IsProbabilityMeasure ν]

local instance labelShift : MulAction (FreeGroup ι) (FreeGroup ι → K) where
  smul g x i := x (g⁻¹ * i)
  one_smul x := by funext i; change x ((1 : FreeGroup ι)⁻¹ * i) = x i; simp
  mul_smul g h x := by funext i; change x ((g*h)⁻¹ * i) = x (h⁻¹ * (g⁻¹ * i)); simp [mul_assoc]

noncomputable abbrev labelMeasure (ι : Type) :=
  Measure.infinitePi (fun _ : FreeGroup ι => ν)

omit [DecidableEq ι] [Fintype ι] [Fintype K] [DecidableEq K] [Nonempty K]
  [MeasurableSingletonClass K] in
theorem label_preserving (g : FreeGroup ι) :
    MeasurePreserving (fun x : FreeGroup ι → K => g • x)
      (labelMeasure ν ι) (labelMeasure ν ι) := by
  let e := Equiv.mulLeft g
  have he : (fun x : FreeGroup ι → K => g • x) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => K) e) := by
    rw [MeasurableEquiv.coe_piCongrLeft]
    funext x i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Equiv.piCongrLeft_apply_apply]
    change x (g⁻¹ * (g * j)) = x j
    simp
  rw [he]
  exact ⟨(MeasurableEquiv.piCongrLeft _ e).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ => ν) e⟩

omit [DecidableEq ι] [Fintype ι] [Fintype K] [DecidableEq K] [Nonempty K] in
theorem label_cylinder (A : Finset (FreeGroup ι)) (w : Config A K) :
    (labelMeasure ν ι).real (wordEvent (itinerary (ι := ι)
      (fun x : FreeGroup ι → K => x 1)) A w) = ∏ i : A, ν.real {w i} := by
  have he : wordEvent (itinerary (ι := ι) (fun x : FreeGroup ι → K => x 1)) A w =
      A.restrict ⁻¹' ({w} : Set (Config A K)) := by
    ext x
    change (∀ i : A, x ((i.val⁻¹)⁻¹ * 1) = w i) ↔ A.restrict x = w
    simp [funext_iff,Finset.restrict]
  rw [he,Measure.real,← Measure.map_apply (by fun_prop) (measurableSet_singleton w),
    labelMeasure,Measure.infinitePi_map_restrict,Measure.pi_singleton,ENNReal.toReal_prod]
  rfl

omit [DecidableEq ι] [Fintype ι] [DecidableEq K] [Nonempty K] [MeasurableSingletonClass K]
  [IsProbabilityMeasure ν] in
theorem label_generates (ι : Type) :
    GeneratesModuloNull ι (labelMeasure ν ι) (fun x : FreeGroup ι → K => x 1) := by
  intro s hs
  refine ⟨s, ?_, Filter.EventuallyEq.rfl⟩
  let m := generateFrom (coordinateEvents (itinerary (ι := ι) (fun x : FreeGroup ι → K => x 1)))
  have hm : @Measurable _ _ m MeasurableSpace.pi (id : (FreeGroup ι → K) → (FreeGroup ι → K)) := by
    apply measurable_pi_iff.mpr
    intro g t _
    have he : (fun x : FreeGroup ι → K => id x g) ⁻¹' t =
        ⋃ k : t, {x : FreeGroup ι → K | x g = k.val} := by ext; simp
    rw [he]
    apply MeasurableSet.iUnion
    intro k
    apply measurableSet_generateFrom
    refine ⟨g,k.val,?_⟩
    ext x
    change x g = k.val ↔ x ((g⁻¹)⁻¹ * 1) = k.val
    simp
  exact hm hs

theorem classical_shift_value (ι : Type) [DecidableEq ι] [Fintype ι] :
    probabilityInvariant (label_preserving (ι := ι) ν) =
      some (spectralSum (fun k => ν.real {k}) : EReal) := by
  rw [probabilityInvariant,normalized_commutative]
  refine iid_action_value _ (fun x => x 1) ?_ (label_generates ν ι) _ ?_ (label_cylinder ν)
  · intro i
    have h : Measurable (fun x : FreeGroup ι → K => x 1) := by fun_prop
    exact h (measurableSet_singleton i)
  · simp

end Entropy
