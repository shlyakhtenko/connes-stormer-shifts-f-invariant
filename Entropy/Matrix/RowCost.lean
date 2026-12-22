import Entropy.Matrix.ConditionalBounds

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

variable (v : H)

def rowEnergy (i : I) (x : H →L[ℂ] H) := ∑ k, ‖star x (siteUnit f i k v)‖ ^ 2

def rowCost (i : I) (t : ℝ) (x : H →L[ℂ] H) :=
  ‖siteUnit f i i (v-x v)‖ ^ 2 + t * rowEnergy f v i x

def rowInf (B : VonNeumannAlgebra H) (i : I) (t : ℝ) :=
  sInf (rowCost f v i t '' (B : Set (H →L[ℂ] H)))

theorem row_decomposition :
    ∑ i, ‖siteUnit f i i v‖ ^ 2 = ‖v‖ ^ 2 := by
  have he := congrArg (vecForm v) (site_unit_sum f)
  simp only [map_sum,mass_form] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  refine he.trans ?_
  simp [vecForm,inner_self_eq_norm_sq_to_K]

theorem row_trace_cost (t : ℝ) (x : H →L[ℂ] H) :
    siteCost f v t x = ∑ i, rowCost f v i (t / Fintype.card I) x := by
  simp only [rowCost,Finset.sum_add_distrib,row_decomposition,← Finset.mul_sum,
    siteCost,traceEnergy,rowEnergy]
  ring

def rowAssembly (X : I → H →L[ℂ] H) := ∑ i, siteUnit f i i * X i

theorem row_assembly_entry (X : I → H →L[ℂ] H) (i : I) :
    siteUnit f i i * rowAssembly f X = siteUnit f i i * X i := by
  simp [rowAssembly,Finset.mul_sum,← mul_assoc,site_unit_mul,ite_mul]

theorem row_assembly_adjoint (X : I → H →L[ℂ] H) (i k : I) :
    star (rowAssembly f X) * siteUnit f i k = star (X i) * siteUnit f i k := by
  have he := congrArg star (row_assembly_entry f X i)
  simp only [star_mul,site_unit_star] at he
  have hm := congrArg (fun b => b * siteUnit f i k) he
  simpa only [mul_assoc,site_unit_mul,if_true] using hm

theorem row_assembly_cost (X : I → H →L[ℂ] H) (i : I) (t : ℝ) :
    rowCost f v i t (rowAssembly f X) = rowCost f v i t (X i) := by
  simp only [rowCost,rowEnergy,map_sub,← ContinuousLinearMap.mul_apply,
    row_assembly_entry,row_assembly_adjoint]

theorem row_inf_le (B : VonNeumannAlgebra H) (i : I) {t : ℝ} (ht : 0 ≤ t)
    (x : H →L[ℂ] H) (hx : x ∈ B) :
    rowInf f v B i t ≤ rowCost f v i t x := by
  unfold rowInf
  refine csInf_le ?_ ⟨x,hx,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  unfold rowCost rowEnergy
  positivity

variable (B : VonNeumannAlgebra H) (hu : ∀ i, siteUnit f i i ∈ B)

include hu in
theorem row_sum_inf [Nonempty I] (q : I → ℝ) {c : ℝ}
    (hc : ∀ x ∈ B, c ≤ ∑ i, rowCost f v i (q i) x) :
    c ≤ ∑ i, rowInf f v B i (q i) := by
  by_contra! h
  let d := (Fintype.card I : ℝ)
  let r := ∑ i, rowInf f v B i (q i)
  let ε := (c-r)/d
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 < ε := div_pos (sub_pos.mpr h) hd
  have he (i : I) : ∃ x ∈ B, rowCost f v i (q i) x < rowInf f v B i (q i) + ε := by
    by_contra! hn
    have hh : rowInf f v B i (q i) + ε ≤ rowInf f v B i (q i) := by
      unfold rowInf
      refine le_csInf ⟨_,0,B.zero_mem,rfl⟩ ?_
      rintro _ ⟨y,hy,rfl⟩
      exact hn y hy
    linarith
  choose X hx hX using he
  have hm : rowAssembly f X ∈ B :=
    B.toStarSubalgebra.sum_mem fun i _ => B.mul_mem (hu i) (hx i)
  have hh := hc _ hm
  simp only [row_assembly_cost] at hh
  have hl := hh.trans_lt (Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ => hX i)
  rw [Finset.sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hl
  change c < r + d*((c-r)/d) at hl
  rw [mul_div_cancel₀ _ hd.ne'] at hl
  linarith

include hu in
theorem row_trace_inf [Nonempty I] {t : ℝ} (ht : 0 ≤ t) :
    siteInf f v B t = ∑ i, rowInf f v B i (t / Fintype.card I) := by
  apply le_antisymm
  · apply row_sum_inf f v B hu
    intro x hx
    rw [← row_trace_cost]
    exact site_inf_le f v B ht x hx
  · apply le_site_inf
    intro x hx
    rw [row_trace_cost]
    exact Finset.sum_le_sum fun i _ => row_inf_le f v B i (by positivity) x hx

end
end Entropy
