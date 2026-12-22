import Entropy.Matrix.MatrixLifting

namespace Entropy
open MeasureTheory
open scoped NNReal
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)
  [MeasurableSpace I] (ν : Measure I) (hν : ∀ i, 0 < ν.real {i})

theorem ratio_occurs [Nontrivial H]
    (hs : ∀ i k, ∃ x, stateEigen M ξ ((massUnit ν hν i / massUnit ν hν k).val : ℝ) x ∧ x ≠ 0)
    (hf : ∀ (u : ℝ≥0ˣ) x, stateEigen M ξ (u.val : ℝ) x → x ≠ 0 → eigenFrame M ξ (u.val : ℝ))
    (g : massRatioGroup ν hν) :
    ∃ x, stateEigen M ξ (g.val.val : ℝ) x ∧ x ≠ 0 := by
  have h1 : stateEigen M ξ 1 1 := ⟨M.one_mem,fun _ _ => by simp⟩
  have ho (u : ℝ≥0ˣ) (hu : u ∈ massRatioGroup ν hν) :
      ∃ x, stateEigen M ξ (u.val : ℝ) x ∧ x ≠ 0 := by
    unfold massRatioGroup at hu
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨i,k⟩,rfl⟩ := hx
      exact hs i k
    | one => exact ⟨1,h1,one_ne_zero⟩
    | mul u v _ _ h k =>
      obtain ⟨x,hx,hne⟩ := h
      obtain ⟨y,hy,hn⟩ := k
      obtain ⟨z,hz⟩ := frame_extend (hf v y hy hn) hne
      exact ⟨_,eigen_multiply M ξ hx (s := (v.val : ℝ)) (y := z.val) z.property,hz⟩
    | inv u _ h =>
      obtain ⟨x,hx,hne⟩ := h
      have hn : (u.val : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr u.ne_zero
      have e : stateEigen M ξ ((u.val : ℝ)*((u⁻¹).val : ℝ)) 1 := by
        rw [← NNReal.coe_mul,← Units.val_mul,mul_inv_cancel]
        exact h1
      have k := eigen_cancel M ξ hn hx e
      rw [mul_one] at k
      exact ⟨_,k,star_ne_zero.mpr hne⟩
  exact ho g.val g.property

end
end Entropy
