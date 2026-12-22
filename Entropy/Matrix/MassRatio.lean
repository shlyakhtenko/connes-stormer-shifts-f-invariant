import Entropy.Matrix.ShiftCharts
import Entropy.Matrix.BinaryRatio
import Entropy.Matrix.DetectRatio

namespace Entropy
open MeasureTheory
open scoped NNReal
noncomputable section
variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  (hν : ∀ i, 0 < ν.real {i})

def massUnit (i : I) : ℝ≥0ˣ :=
  Units.mk0 (⟨ν.real {i},(hν i).le⟩ : ℝ≥0)
    (fun h => (hν i).ne' (congrArg NNReal.toReal h))

def massRatioGroup : Subgroup ℝ≥0ˣ :=
  Subgroup.closure (Set.range fun ij : I × I => massUnit ν hν ij.1 / massUnit ν hν ij.2)

omit [Fintype I] [DecidableEq I] [DecidableEq G] [MeasurableSingletonClass I] [IsProbabilityMeasure ν] in
theorem mass_ratio_mem {A : Finset G} (i k : Config A I)
    (u : ℝ≥0ˣ) (hu : (u.val : ℝ) = (blockWeight (rootMass ν) i / blockWeight (rootMass ν) k)^2) :
    u ∈ massRatioGroup ν hν := by
  have h (a b : I) : ((massUnit ν hν a / massUnit ν hν b).val : ℝ) =
      ν.real {a} / ν.real {b} := by
    rw [Units.val_div_eq_div_val,NNReal.coe_div]
    rfl
  have he : u = ∏ g : A, massUnit ν hν (i g) / massUnit ν hν (k g) := by
    apply Units.ext
    apply NNReal.eq
    change (u.val : ℝ) = ((Units.coeHom ℝ≥0 (∏ g : A, massUnit ν hν (i g) / massUnit ν hν (k g))) : ℝ)
    rw [hu,map_prod,NNReal.coe_prod]
    simp only [Units.coeHom_apply]
    simp only [h,blockWeight,rootMass,div_pow,← Finset.prod_pow,Real.sq_sqrt measureReal_nonneg,
      Finset.prod_div_distrib]
  rw [he]
  exact Subgroup.prod_mem _ fun g _ => Subgroup.subset_closure ⟨(i g,k g),rfl⟩

end
end Entropy
