import Entropy.Matrix.Multiply

namespace Entropy
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M : AlgebraData} (r : FunctionAlgebra μ M)

theorem conjugate_right (a : M) :
    star (multiplyL2 r (star a) (constantVector μ)) = multiplyL2 r a (constantVector μ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (multiplyL2 r (star a) (constantVector μ)),
    multiplyL2_ae r (star a) (constantVector μ),multiplyL2_ae r a (constantVector μ),
    constantVector_ae μ,Lp.coeFn_star (r.rep a)] with z h f g e j
  simp [h,f,g,e,r.adj,j]

def concreteFunctions : FunctionModel μ (multiplicationModel r) where
  fn x := r.rep x
  integrable x := (Lp.memLp (r.rep x)).integrable le_top
  faithful _ _ h := r.rep.injective (Lp.ext h)
  zero := by rw [map_zero]; exact Lp.coeFn_zero ℂ ∞ μ
  mul := r.mul
  state := vector_state r
  right := conjugate_right r

theorem concrete_indicators : HasIndicators (concreteFunctions r) := by
  constructor
  · exact r.unit
  · intro x y
    change ⇑(r.rep (x+y)) =ᵐ[μ] _
    rw [map_add]
    exact Lp.coeFn_add (r.rep x) (r.rep y)
  · intro u hu
    let b := indicatorConstLp ∞ hu (measure_ne_top μ u) (1 : ℂ)
    have hb : ⇑b =ᵐ[μ] u.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    refine ⟨r.rep.symm b,r.rep.injective ?_,?_⟩
    · rw [r.adj,r.rep.apply_symm_apply]
      apply Lp.ext
      filter_upwards [Lp.coeFn_star b,hb] with z h e
      by_cases hz : z ∈ u <;> simp [h,e,hz]
    · change ⇑(r.rep (r.rep.symm b)) =ᵐ[μ] _
      rwa [r.rep.apply_symm_apply]

theorem multiplication_normal
    (e : StrongDual ℂ (Lp ℂ 1 μ) ≃ₗᵢ[ℂ] M)
    (he : ∀ a w, e.symm a w = ∫ z, r.rep a z * w z ∂μ)
    (x y : Lp ℂ 2 μ) : ∃ w : Lp ℂ 1 μ, ∀ a : M,
      ⟪x,(multiplicationModel r).act a y⟫_ℂ = e.symm a w := by
  let f := fun z => ⟪x z,y z⟫_ℂ
  have hf : MemLp f 1 μ := memLp_one_iff_integrable.mpr (L2.integrable_inner x y)
  refine ⟨hf.toLp f,?_⟩
  intro a
  change ⟪x,multiplyL2 r a y⟫_ℂ = _
  rw [L2.inner_def,he]
  apply integral_congr_ae
  filter_upwards [multiplyL2_ae r a y,hf.coeFn_toLp] with z h h'
  rw [h,h']
  simp [f,mul_assoc]

end
end Entropy
