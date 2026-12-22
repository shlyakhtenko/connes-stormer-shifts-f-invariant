import Entropy.Matrix.ChartConditional

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open Unitary
variable [Nonempty I] (v : H) (hv : ‖v‖ = 1)

def independentSites (A N : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ A, ∀ y ∈ N, vecForm v (x*y) = vecForm v x * vecForm v y

include hf in
omit [Nonempty I] in
theorem diagonal_independent
    (hd : ∀ i j, i ≠ j → vecForm v (siteUnit f i j) = 0) :
    diagonalProduct f v N ↔ independentSites v A N := by
  have he (i j : I) (y : H →L[ℂ] H) :
      vecForm v (siteUnit f i j) * vecForm v y =
        if i = j then (siteMass f v i : ℂ) * vecForm v y else 0 := by
    by_cases hij : i = j
    · subst j; rw [mass_form,if_pos rfl]
    · rw [hd i j hij,zero_mul,if_neg hij]
  constructor
  · intro hp x hx y hy
    obtain ⟨X,rfl⟩ := (hf _).mp hx
    clear hx
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add a b ha hb => rw [map_add,add_mul,map_add,ha,hb,map_add,add_mul]
    | h_std_basis i j z =>
      have hu : single i j z = z • single i j (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [hu,map_smul,smul_mul_assoc,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
      exact congrArg (z * ·) ((hp i j y hy).trans (he i j y).symm)
  · intro hp i j y hy
    exact (hp _ (unit_mem_factor f hf i j) y hy).trans (he i j y)

set_option maxHeartbeats 900000 in
include hf hv in
theorem conditional_upper_iff (h : A ≤ N.commutant) :
    traceConditional f v A N ≤ vonEntropy (vectorDensity f v hv) ∧
    (traceConditional f v A N = vonEntropy (vectorDensity f v hv) ↔ independentSites v A N) := by
  let D := vectorDensity f v hv
  let U := eigenRotation D
  let e := (conjStarAlgAut ℂ (Matrix I I ℂ) U).symm
  let g := rechart f e
  have hg := rechart_factor f hf e
  have he (i j : I) : vecForm v (siteUnit g i j) =
      if i = j then (weights D i : ℂ) else 0 := rotated_unit f v hv i j
  have hw : siteMass g v = weights D := by
    funext i
    apply Complex.ofReal_injective
    rw [← mass_form,he,if_pos rfl]
  have hz (i j : I) (hij : i ≠ j) : vecForm v (siteUnit g i j) = 0 := by rw [he,if_neg hij]
  have hm := conditional_mass g hg v hv h
  rw [diagonal_independent g hg v hz,hw] at hm
  rw [← rechart_conditional f hf v h e (site_trace_rotate U)]
  exact hm

include hf hv in
theorem conditional_lower_iff (h : A ≤ N.commutant) :
    -vonEntropy (vectorDensity f v hv) ≤ traceConditional f v A N ∧
    (traceConditional f v A N = -vonEntropy (vectorDensity f v hv) ↔
      independentSites v A (A ⊔ N).commutant) := by
  have hh : A ≤ (A ⊔ N).commutant.commutant := by rw [commutant_commutant]; exact le_sup_left
  have hd := trace_duality f hf v hv h
  obtain ⟨hu,he⟩ := conditional_upper_iff f hf v hv hh
  rw [← he]
  constructor
  · linarith
  · constructor <;> intro <;> linarith

end
end Entropy
