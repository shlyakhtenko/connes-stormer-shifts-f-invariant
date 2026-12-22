import Entropy.Matrix.StateTrace
import Entropy.Matrix.ShiftCharts

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)
  (hn : ⟪ξ,ξ⟫_ℂ = 1) (hs : ∀ a ∈ M, a ξ = 0 → a = 0)

def vectorPositive : (vnData M).carrier →ₚ[ℂ] ℂ where
  toLinearMap := (vectorForm M ξ ξ).toLinearMap
  monotone' := by
    intro a b hab
    change vectorForm M ξ ξ a ≤ vectorForm M ξ ξ b
    rw [← sub_nonneg,← map_sub]
    obtain ⟨x,hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
    erw [hx]
    change 0 ≤ ⟪ξ,(star x.val) (x.val ξ)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    rw [inner_self_eq_norm_sq_to_K]
    change 0 ≤ (‖x.val ξ‖ : ℂ)^2
    rw [← Complex.ofReal_pow,Complex.nonneg_iff]
    exact ⟨sq_nonneg _,rfl⟩

def faithfulVector (hn : ⟪ξ,ξ⟫_ℂ = 1) (hs : ∀ a ∈ M, a ξ = 0 → a = 0) :
    FaithfulNormalState M where
  ρ := vectorPositive M ξ
  unit := hn
  faithful := by
    intro a ha
    change ⟪ξ,(star a.val) (a.val ξ)⟫_ℂ = 0 at ha
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_zero] at ha
    exact Subtype.ext (hs a.val a.property ha)
  normal := ⟨preVector M ξ ξ,fun _ => rfl⟩

def faithfulCentralizer (hn : ⟪ξ,ξ⟫_ℂ = 1) (hs : ∀ a ∈ M, a ξ = 0 → a = 0) :=
  faithfulVector (stateCentralizer M ξ) ξ hn
    (fun a ha => hs a ((stateCentralizer_iff M ξ a).mp ha).1)

theorem centralizer_state_pair (a b : (stateCentralizer M ξ).toStarSubalgebra) :
    (modularPair (faithfulCentralizer M ξ hn hs).model).form a b =
      ⟪ξ,a.val (b.val ξ)⟫_ℂ := by
  refine state_trace_pair (faithfulCentralizer M ξ hn hs) ?_ a b
  intro x y
  exact ((stateCentralizer_iff M ξ x.val).mp x.property).2 y.val
    ((stateCentralizer_iff M ξ y.val).mp y.property).1

variable {A : AlgebraData} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (p : VectorPairing A H) (q : VectorPairing A K) (he : ∀ a b, p.form a b = q.form a b)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (u : Channel (fullMatrix ι) A)

omit [CompleteSpace H] in
include he in
theorem same_form_joint (v : Channel (fullMatrix κ) A) :
    jointDensity p u v = jointDensity q u v := by
  apply density_ext
  ext i j
  exact he (u (Matrix.single j.1 i.1 1)) (v (Matrix.single i.2 j.2 1))

omit [CompleteSpace H] in
include he in
theorem same_form_tests : matrixTestValues p u = matrixTestValues q u := by
  ext x
  unfold matrixTestValues
  simp only [Set.mem_setOf_eq,same_form_joint p q he u]

end
end Entropy
