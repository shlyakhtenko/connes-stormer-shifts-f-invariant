import Entropy.Matrix.Spectral
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.NNReal.Defs

namespace Entropy
open scoped NNReal ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def eigenUnit (D : Density I) (hd : D.matrix.PosDef) (i : I) : ℝ≥0ˣ :=
  Units.mk0 (⟨weights D i, weights_nonneg D i⟩ : ℝ≥0)
    (fun h => (show 0 < weights D i from hd.eigenvalues_pos i).ne'
      (congrArg NNReal.toReal h))

def ratioGroup (D : Density I) (hd : D.matrix.PosDef) : Subgroup ℝ≥0ˣ :=
  Subgroup.closure (Set.range fun ij : I × I => eigenUnit D hd ij.1 / eigenUnit D hd ij.2)

variable (D E : Density (Fin 2)) (hd : D.matrix.PosDef) (he : E.matrix.PosDef)

theorem binary_ratio_group : ratioGroup D hd =
    Subgroup.zpowers (eigenUnit D hd 0 / eigenUnit D hd 1) := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨⟨i,j⟩,rfl⟩
    have h := Subgroup.mem_zpowers (eigenUnit D hd 0 / eigenUnit D hd 1)
    fin_cases i <;> fin_cases j
    · simp
    · exact h
    · simpa only [inv_div] using Subgroup.inv_mem _ h
    · simp
  · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure ⟨(0,1),rfl⟩)

theorem binary_generator {x y : ℝ≥0ˣ} (h : Subgroup.zpowers x = Subgroup.zpowers y) :
    x = y ∨ x⁻¹ = y := by
  by_cases hx : x = 1
  · left
    have hy : y ∈ Subgroup.zpowers x := h.symm ▸ Subgroup.mem_zpowers y
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    simp [hx]
  exact (Subgroup.zpowers_eq_zpowers_iff (not_isOfFinOrder_of_isMulTorsionFree hx)).mp h

theorem binary_weights (h : ratioGroup D hd = ratioGroup E he) :
    ∃ e : Equiv.Perm (Fin 2), ∀ i, weights D i = weights E (e i) := by
  rw [binary_ratio_group,binary_ratio_group] at h
  have aux (i j : Fin 2) (hs : weights D i + weights D j = 1)
      (hr : eigenUnit D hd i / eigenUnit D hd j = eigenUnit E he 0 / eigenUnit E he 1) :
      weights D i = weights E 0 ∧ weights D j = weights E 1 := by
    have ht := weights_sum E
    rw [Fin.sum_univ_two] at ht
    have hq := congrArg (fun a : ℝ≥0ˣ => (a.val : ℝ)) hr
    simp only [Units.val_div_eq_div_val,NNReal.coe_div] at hq
    change weights D i / weights D j = weights E 0 / weights E 1 at hq
    have hmul := (div_eq_div_iff (show 0 < weights D j from hd.eigenvalues_pos j).ne'
      (show 0 < weights E 1 from he.eigenvalues_pos 1).ne').mp hq
    constructor <;> nlinarith [congrArg (weights D i * ·) ht,congrArg (weights E 0 * ·) hs]
  have hs := weights_sum D
  rw [Fin.sum_univ_two] at hs
  rcases binary_generator h with h | h
  · obtain ⟨h0,h1⟩ := aux 0 1 hs h
    refine ⟨Equiv.refl _,fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1
  · rw [inv_div] at h
    obtain ⟨h1,h0⟩ := aux 1 0 ((add_comm _ _).trans hs) h
    refine ⟨Equiv.swap 0 1,fun i => ?_⟩
    fin_cases i
    · simpa using h0
    · simpa using h1

end
end Entropy
