import Entropy.Matrix.InfiniteMatrix
import Entropy.Matrix.WaveCoefficients

namespace Entropy
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped Classical
variable {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

def diagonalEval (a : waveAlgebra (G → I)) (z : G → I) := waveOp a (lp.single 2 z 1) z

omit [DecidableEq G] [DecidableEq I] [Fintype I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem diagonal_bound (a : waveAlgebra (G → I)) (z : G → I) :
    ‖diagonalEval a z‖ ≤ ‖a‖ := by
  unfold diagonalEval
  apply (lp.norm_apply_le_norm (by norm_num) _ _).trans
  apply ((waveOp a).le_opNorm _).trans
  rw [lp.norm_single (by norm_num),norm_one,mul_one]
  exact le_rfl

omit [DecidableEq G] [DecidableEq I] [Fintype I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem diagonal_continuous (z : G → I) :
    Continuous (fun a : waveAlgebra (G → I) => diagonalEval a z) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  exact diagonal_bound (a-b) z

theorem diagonal_local (A : Finset G) (a : waveAlgebra (G → I))
    (ha : a ∈ StarAlgebra.adjoin ℂ (⋃ g ∈ A, Set.range (waveSite (I := I) g))) :
    Measurable (diagonalEval a) := by
  obtain ⟨f,hf⟩ := concrete_block (T := waveAlgebra (G → I)) waveSite wave_sites_commute A
  have ha' : a ∈ f.range := (concrete_range (T := waveAlgebra (G → I)) waveSite wave_sites_commute A f hf).ge ha
  obtain ⟨x,rfl⟩ := ha'
  clear ha
  change Measurable (diagonalEval (f x))
  induction x using Matrix.induction_on' with
  | h_zero =>
    rw [map_zero]
    change Measurable (fun _ : G → I => (0 : ℂ))
    exact measurable_const
  | h_add x y hx hy =>
    rw [map_add]
    exact hx.add hy
  | h_std_basis i j c =>
    have he : f (single i j c) = c • tensorWord waveWords i j := by
      have h : concreteUnits (T := waveAlgebra (G → I)) waveSite wave_sites_commute =
          (waveWords : SiteUnits G I (waveAlgebra (G → I))) := by
        unfold concreteUnits waveWords
        congr 1
        funext g k l
        exact wave_single g k l
      rw [← h,← hf,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he]
    suffices hm : Measurable (diagonalEval (tensorWord waveWords i j)) from
      (measurable_const (a := c)).smul hm
    unfold diagonalEval
    simp_rw [wave_word_diagonal]
    apply Measurable.ite _ measurable_const measurable_const
    by_cases h : i = j
    · simp only [h,true_and]
      exact (show Measurable (A.restrict : (G → I) → Config A I) by fun_prop)
        (measurableSet_singleton j)
    · simp [h]

theorem diagonal_measurable (a : siteClosure (T := waveAlgebra (G → I)) waveSite) :
    Measurable (diagonalEval a.val) := by
  have ha := a.property
  unfold siteClosure at ha
  rw [← SetLike.mem_coe,StarSubalgebra.topologicalClosure_coe,site_adjoin_union (T := waveAlgebra (G → I)) waveSite] at ha
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp ha
  apply measurable_of_tendsto_metrizable (f := fun n => diagonalEval (u n))
  · intro n
    obtain ⟨A,hA⟩ := Set.mem_iUnion.mp (hu n)
    exact diagonal_local A _ hA
  · exact tendsto_pi_nhds.mpr fun z => (diagonal_continuous z).continuousAt.tendsto.comp ht

variable (ν : Measure I) [IsProbabilityMeasure ν]

theorem diagonal_integrable (a : siteClosure (T := waveAlgebra (G → I)) waveSite) :
    Integrable (diagonalEval a.val) (Measure.infinitePi (fun _ : G => ν)) :=
  (integrable_const ‖a.val‖).mono' (diagonal_measurable a).aestronglyMeasurable
    (Eventually.of_forall (diagonal_bound a.val))

def productFunctional (G : Type) [DecidableEq G] :
    siteClosure (T := waveAlgebra (G → I)) waveSite →L[ℂ] ℂ := by
  let L : siteClosure (T := waveAlgebra (G → I)) waveSite →ₗ[ℂ] ℂ := {
    toFun a := ∫ z, diagonalEval a.val z ∂Measure.infinitePi (fun _ : G => ν)
    map_add' a b := integral_add (diagonal_integrable ν a) (diagonal_integrable ν b)
    map_smul' c a := integral_smul c (diagonalEval a.val) }
  refine L.mkContinuous 1 fun a => ?_
  rw [one_mul]
  have h := norm_integral_le_of_norm_le_const
    (μ := Measure.infinitePi (fun _ : G => ν)) (Eventually.of_forall (diagonal_bound a.val))
  rw [probReal_univ,mul_one] at h
  exact h

theorem productFunctional_one (G : Type) [DecidableEq G] :
    productFunctional ν G 1 = 1 := by
  change (∫ z : G → I, lp.single (E := fun _ : G → I => ℂ) 2 z 1 z
    ∂Measure.infinitePi (fun _ : G => ν)) = 1
  simp

open scoped ComplexOrder InnerProductSpace

omit [DecidableEq G] [DecidableEq I] [Fintype I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem diagonal_positive (a : waveAlgebra (G → I)) (z : G → I) :
    0 ≤ diagonalEval (star a * a) z := by
  let v : Wave (G → I) := lp.single 2 z 1
  have h : (0 : ℂ) ≤ ⟪v, (waveOp a).adjoint (waveOp a v)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    rw [inner_self_eq_norm_sq_to_K]
    change 0 ≤ (Complex.ofReal ‖waveOp a v‖)^2
    rw [← Complex.ofReal_pow,Complex.nonneg_iff]
    exact ⟨sq_nonneg _,rfl⟩
  unfold v at h
  rw [lp.inner_single_left] at h
  simpa only [RCLike.inner_apply,mul_one,map_one] using h

theorem productFunctional_positive (a : siteClosure (T := waveAlgebra (G → I)) waveSite) :
    0 ≤ productFunctional ν G (star a * a) := by
  change 0 ≤ ∫ z, diagonalEval (star a.val * a.val) z ∂Measure.infinitePi (fun _ : G => ν)
  exact integral_nonneg (diagonal_positive a.val)

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem wave_word_local (A : Finset G) (i j : Config A I) :
    tensorWord waveWords i j ∈ siteClosure (T := waveAlgebra (G → I)) waveSite := by
  obtain ⟨f,hf⟩ := concrete_block (T := waveAlgebra (G → I)) waveSite wave_sites_commute A
  have h : concreteUnits (T := waveAlgebra (G → I)) waveSite wave_sites_commute =
      (waveWords : SiteUnits G I (waveAlgebra (G → I))) := by
    unfold concreteUnits waveWords
    congr 1
    funext g k l
    exact wave_single g k l
  rw [← h,← hf]
  apply StarSubalgebra.le_topologicalClosure
  have hr := concrete_range (T := waveAlgebra (G → I)) waveSite wave_sites_commute A f hf
  have hm : f.range ≤ StarAlgebra.adjoin ℂ (⋃ g, Set.range (waveSite (I := I) (G := G) g)) := by
    rw [hr]
    apply StarAlgebra.adjoin_mono
    exact Set.iUnion₂_subset fun g _ => Set.subset_iUnion (fun k : G => Set.range (waveSite (I := I) k)) g
  exact hm ⟨_,rfl⟩

theorem productFunctional_word (A : Finset G) (i j : Config A I) :
    productFunctional ν G ⟨tensorWord waveWords i j,wave_word_local A i j⟩ =
      if i = j then ∏ g : A, (ν.real {i g} : ℂ) else 0 :=
  wave_product_integral ν A i j

end
end Entropy
