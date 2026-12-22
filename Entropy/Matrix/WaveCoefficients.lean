import Entropy.Matrix.WaveSites
import Mathlib.Probability.ProductMeasure

namespace Entropy
open Finset
noncomputable section
variable {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I] [Nonempty I]

def overwrite {A : Finset G} (y : Config A I) (z : G → I) (g : G) :=
  if h : g ∈ A then y ⟨g,h⟩ else z g

def waveWords : SiteUnits G I (waveAlgebra (G → I)) where
  unit := waveUnit
  comm := waveUnit_commute

def waveOp {Ω : Type} (a : waveAlgebra Ω) : Wave Ω →L[ℂ] Wave Ω := a

omit [Fintype I] [Nonempty I] in
theorem wave_word_apply (A : Finset G) (x y : Config A I) (v : Wave (G → I)) (z : G → I) :
    waveOp (tensorWord waveWords x y) v z =
      if A.restrict z = x then v (overwrite y z) else 0 := by
  induction A using Finset.induction_on generalizing z with
  | empty =>
    have he : (∅ : Finset G).restrict z = x :=
      funext fun i => False.elim (notMem_empty _ i.property)
    have ho : overwrite y z = z := by funext g; simp [overwrite]
    rw [if_pos he,ho]
    simp only [tensorWord,noncommProd_empty]
    rfl
  | @insert g A hg ih =>
    obtain ⟨x,rfl⟩ := (insertConfig hg).surjective x
    obtain ⟨y,rfl⟩ := (insertConfig hg).surjective y
    have hr : (insert g A).restrict z = insertConfig hg x ↔ z g = x.1 ∧ A.restrict z = x.2 := by
      rw [← Equiv.symm_apply_eq,Prod.ext_iff]
      rfl
    have hu : A.restrict (Function.update z g y.1) = A.restrict z := by
      funext i
      exact Function.update_of_ne (show i.val ≠ g from fun h => hg (h ▸ i.property)) _ _
    have ho : overwrite (insertConfig hg y) z = overwrite y.2 (Function.update z g y.1) := by
      funext k
      by_cases h : k = g
      · subst k; simp [overwrite,insertConfig,mergeConfig,hg]
      · simp [overwrite,insertConfig,mergeConfig,h]
    rw [word_insert]
    change waveUnit g x.1 y.1 (waveOp (tensorWord waveWords x.2 y.2) v) z = _
    rw [waveUnit_apply,ih,hu,ho,if_congr hr rfl rfl,ite_and]

open scoped Classical in
omit [Fintype I] [Nonempty I] in
theorem wave_word_diagonal (A : Finset G) (x y : Config A I) (z : G → I) :
    waveOp (tensorWord waveWords x y)
        (lp.single 2 z 1) z = if x = y ∧ A.restrict z = x then 1 else 0 := by
  rw [wave_word_apply]
  have ho : overwrite y z = z ↔ A.restrict z = y := by
    constructor
    · intro h
      funext i
      simpa [overwrite,i.property,Finset.restrict] using (congrFun h i.val).symm
    · intro h
      subst y
      funext g
      simp [overwrite,Finset.restrict]
  by_cases h : A.restrict z = x
  · rw [if_pos h]
    simp [Pi.single_apply,ho,h]
  · simp [h]

open MeasureTheory
variable [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
open scoped Classical in
omit [Fintype I] [Nonempty I] in
theorem wave_product_integral (A : Finset G) (x y : Config A I) :
    (∫ z : G → I, waveOp (tensorWord waveWords x y) (lp.single 2 z 1) z
      ∂Measure.infinitePi (fun _ : G => ν)) =
      if x = y then ∏ i : A, (ν.real {x i} : ℂ) else 0 := by
  simp_rw [wave_word_diagonal]
  by_cases h : x = y
  · let μ := Measure.infinitePi (fun _ : G => ν)
    let E := (A.restrict : (G → I) → Config A I) ⁻¹' ({x} : Set (Config A I))
    have hm : MeasurableSet E := (show Measurable (A.restrict : (G → I) → Config A I)
      by fun_prop) (measurableSet_singleton x)
    have he : μ.real E = ∏ i : A, ν.real {x i} := by
      unfold E
      rw [Measure.real,← Measure.map_apply
        (show Measurable (A.restrict : (G → I) → Config A I) by fun_prop)
        (measurableSet_singleton x)]
      unfold μ
      rw [Measure.infinitePi_map_restrict,Measure.pi_singleton,ENNReal.toReal_prod]
      rfl
    subst y
    simp only [true_and,if_true]
    have hi (z : G → I) : (if A.restrict z = x then (1 : ℂ) else 0) =
        E.indicator (fun _ => (1 : ℂ)) z := by simp [E,Set.indicator]
    simp_rw [hi]
    change (∫ z, E.indicator (fun _ => (1 : ℂ)) z ∂μ) = _
    rw [integral_indicator hm,setIntegral_const,he]
    simp [Complex.ofReal_prod]
  · simp [h]

end
end Entropy
