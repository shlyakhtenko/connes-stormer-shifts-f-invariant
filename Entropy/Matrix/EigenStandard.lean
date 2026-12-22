import Entropy.Matrix.EigenCommutant
import Entropy.Matrix.ShiftEigenSpan

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

theorem eigen_standard (h : eigenSpanState M ξ) :
    let m := eigenModel M ξ h
    m.ξ = ξ ∧ (∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x) ∧
    (∀ a ∈ M, a ξ = 0 → a = 0) ∧ oppositeCyclic M ξ ∧
    mirror m '' (M : Set (H →L[ℂ] H)) = (M.commutant : Set (H →L[ℂ] H)) ∧
    tomitaCoreRange m ∧ (∀ a ∈ M, 0 ≤ (⟪a ξ,m.J (star a ξ)⟫_ℂ).re) ∧
    ∀ (a : H →L[ℂ] H) (c : ℝ), 0 < c →
      (stateEigen M ξ (c^2) a ↔ a ∈ M ∧ m.J (star a ξ) = (c : ℂ) • a ξ) := by
  intro m
  have hs : realizesEigenState M ξ m := eigen_model_spec M ξ h
  have hξ := hs.1
  obtain ⟨ha,hd⟩ := hs.2
  have hop : oppositeCyclic M ξ := by
    rw [← hξ]
    exact opposite_cyclic m ha (spectral_cyclic m hd)
  refine ⟨hξ,ha,?_,hop,eigen_commutant_range m ha hd,spectral_core_range m ha hd,
    fun a h₁ => eigen_model_positive M ξ m hs h₁,?_⟩
  · intro a ha' hz
    apply ContinuousLinearMap.ext
    intro x
    change a x = 0
    refine hop.induction_on (p := fun y => a y = 0) x
      (isClosed_eq a.continuous continuous_const) ?_
    intro b
    change (a*b.val) ξ = 0
    rw [mem_commutant_iff.mp b.property a ha',ContinuousLinearMap.mul_apply,hz,map_zero]
  intro a c hc
  rw [← hξ]
  exact ⟨fun he => ⟨he.1,spectral_conjugation m ha hd hc he⟩,
    fun he => modular_eigen m ha a he.1 c he.2⟩

open MeasureTheory

theorem shift_standard_commutant {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
    (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i}) :
    let p := matrixProductState ν G
    let N := shiftClosure ν G
    let m := eigenModel N (cyclicVector p) (shift_eigen_span ν G hν)
    mirror m '' (N : Set (p.GNS →L[ℂ] p.GNS)) =
      (N.commutant : Set (p.GNS →L[ℂ] p.GNS)) :=
  (eigen_standard _ _ (shift_eigen_span ν G hν)).2.2.2.2.1

end
end Entropy
