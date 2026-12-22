import Entropy.Matrix.ProductState

namespace Entropy
open MeasureTheory
open scoped Classical
variable {G I : Type} [Group G]

theorem diagonal_translate (g : G) (a : waveAlgebra (G → I)) (x : G → I) :
    diagonalEval (waveAction G I g (waveOp a)) x =
      diagonalEval a (permConfig g x) := by
  have h : (shiftWave g).symm (lp.single 2 x 1) = lp.single 2 (permConfig g x) 1 := by
    apply lp.ext
    funext y
    rw [shiftWave_symm,lp.single_apply,lp.single_apply,Pi.single_apply,Pi.single_apply]
    change (if (permConfig g).symm y = x then (1 : ℂ) else 0) = _
    simp only [Equiv.symm_apply_eq]
  change shiftWave g (waveOp a ((shiftWave g).symm (lp.single 2 x 1))) x = _
  rw [h,shiftWave_apply]
  rfl

variable [MeasurableSpace I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem permConfig_preserving (g : G) :
    MeasurePreserving (permConfig (I := I) g) (Measure.infinitePi (fun _ : G => ν))
      (Measure.infinitePi (fun _ : G => ν)) := by
  let e := Equiv.mulLeft g⁻¹
  have he : ⇑(permConfig (I := I) g) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => I) e) := by
    rw [MeasurableEquiv.coe_piCongrLeft]
    funext x i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Equiv.piCongrLeft_apply_apply]
    change x (g * (g⁻¹ * j)) = x j
    simp
  rw [he]
  exact ⟨(MeasurableEquiv.piCongrLeft _ e).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ => ν) e⟩

variable [DecidableEq G] [Fintype I] [Nonempty I] [DecidableEq I] [MeasurableSingletonClass I]

theorem productFunctional_invariant (g : G)
    (a : siteClosure (T := waveAlgebra (G → I)) waveSite) :
    productFunctional ν G
      (innerAction (T := waveAlgebra (G → I)) waveSite (waveAction G I) wave_covariant g a) =
      productFunctional ν G a := by
  let μ := Measure.infinitePi (fun _ : G => ν)
  have h := permConfig_preserving ν g
  change (∫ x, diagonalEval (waveAction G I g (waveOp a.val)) x ∂μ) =
      ∫ x, diagonalEval a.val x ∂μ
  simp_rw [diagonal_translate]
  exact (integral_map h.measurable.aemeasurable
    (diagonal_measurable a).aestronglyMeasurable).symm.trans
      (congrArg (fun m => ∫ x, diagonalEval a.val x ∂m) h.map_eq)

end Entropy
