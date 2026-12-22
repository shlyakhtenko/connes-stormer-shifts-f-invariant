import Entropy.Matrix.FiniteBernoulli
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
open scoped ComplexOrder
namespace Entropy
noncomputable section
variable (B : Block)

def regularTrace := (LinearMap.trace ℂ B.carrier).comp (Algebra.lmul ℂ B.carrier).toLinearMap

theorem regular_trace_pos (a : B) (ha : 0 < a) : 0 < regularTrace B a := by
  letI : Nontrivial B.carrier := ⟨⟨0,a,ha.ne⟩⟩
  let f := Algebra.lmul ℂ B.carrier a
  have he (z : ℂ) : z ∈ f.charpoly.roots ↔ z ∈ spectrum ℂ a := by
    rw [Polynomial.mem_roots f.charpoly_monic.ne_zero,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly,Module.End.hasEigenvalue_iff_mem_spectrum,
      spectrum.mem_iff,spectrum.mem_iff]
    unfold f
    rw [← (Algebra.lmul ℂ B.carrier).commutes,← map_sub,Algebra.lmul_isUnit_iff]
  change 0 < LinearMap.trace ℂ B.carrier f
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  have h : (‖a‖ : ℂ) ∈ f.charpoly.roots :=
    (he _).mpr (spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg ha.le))
  have hn (z) (hz : z ∈ f.charpoly.roots) : 0 ≤ z :=
    spectrum_nonneg_of_nonneg ha.le ((he z).mp hz)
  exact lt_of_lt_of_le (Complex.pos_iff.mpr ⟨norm_pos_iff.mpr ha.ne',rfl⟩)
    (Multiset.single_le_sum hn _ h)

def regularFunctional : B →ₚ[ℂ] ℂ where
  toLinearMap := regularTrace B
  monotone' := by
    intro a b h
    change regularTrace B a ≤ regularTrace B b
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    rw [← sub_nonneg,← map_sub]
    exact (regular_trace_pos B _ (sub_pos.mpr h)).le

theorem finite_block_coordinates :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty ((sumAlgebra (fun i => Fin (d i))).carrier ≃⋆ₐ[ℂ] B.carrier) := by
  obtain ⟨n,d,hd,⟨e⟩⟩ := finite_cstar_coordinates B (regularFunctional B) (regular_trace_pos B)
  exact ⟨n,d,hd,⟨e.symm⟩⟩

end
end Entropy
