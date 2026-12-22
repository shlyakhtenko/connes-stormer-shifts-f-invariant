import Entropy.Matrix.MassRatio
namespace Entropy
open MeasureTheory
open scoped NNReal
noncomputable section

def ratioInclusion (B : Subgroup ℝ≥0ˣ) : B →* ℝ where
  toFun b := b.val.val
  map_mul' _ _ := rfl
  map_one' := rfl

theorem ratio_injective (B : Subgroup ℝ≥0ˣ) : Function.Injective (ratioInclusion B) :=
  fun _ _ h => Subtype.ext (Units.ext (NNReal.eq h))

theorem ratio_positive (B : Subgroup ℝ≥0ˣ) (b : B) : 0 < ratioInclusion B b :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr b.val.ne_zero)

variable {I : Type} [MeasurableSpace I] (ν : Measure I) (hν : ∀ i, 0 < ν.real {i})
  {B : Subgroup ℝ≥0ˣ} (hB : massRatioGroup ν hν = B)

include hB in
theorem relative_masses [Nonempty I] :
    ∃ p : I → B, ∀ i k, ratioInclusion B (p i / p k) = ν.real {i} / ν.real {k} := by
  let r := Classical.arbitrary I
  have h (i : I) : massUnit ν hν i / massUnit ν hν r ∈ B := by
    rw [← hB]
    exact Subgroup.subset_closure ⟨(i,r),rfl⟩
  let p := fun i => (⟨_,h i⟩ : B)
  refine ⟨p,fun i k => ?_⟩
  change (((massUnit ν hν i / massUnit ν hν r) /
    (massUnit ν hν k / massUnit ν hν r)).val : ℝ) = _
  rw [div_div_div_cancel_right,Units.val_div_eq_div_val,NNReal.coe_div]
  rfl

include hB in
theorem ratio_block {G : Type} [DecidableEq G] {A : Finset G} (i k : Config A I) :
    ∃ g : B, ratioInclusion B g = (blockWeight (rootMass ν) i / blockWeight (rootMass ν) k)^2 := by
  let u := ∏ a : A, massUnit ν hν (i a) / massUnit ν hν (k a)
  have hu : u ∈ B := by
    rw [← hB]
    exact Subgroup.prod_mem _ fun a _ => Subgroup.subset_closure ⟨(i a,k a),rfl⟩
  refine ⟨⟨u,hu⟩,?_⟩
  change ((Units.coeHom ℝ≥0 (∏ a : A, massUnit ν hν (i a) / massUnit ν hν (k a))) : ℝ) = _
  rw [map_prod,NNReal.coe_prod]
  have e (a b : I) : ((massUnit ν hν a / massUnit ν hν b).val : ℝ) =
      ν.real {a} / ν.real {b} := by
    rw [Units.val_div_eq_div_val,NNReal.coe_div]
    rfl
  simp only [Units.coeHom_apply,e,blockWeight,rootMass,div_pow,← Finset.prod_pow,
    Real.sq_sqrt measureReal_nonneg,Finset.prod_div_distrib]

end
end Entropy
