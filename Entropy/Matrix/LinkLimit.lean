import Entropy.Matrix.WeakEigen
import Mathlib.Order.Zorn

namespace Entropy
open VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H}

variable {J : Type} {F : Ultrafilter J} {X : J → H →L[ℂ] H} {x : H →L[ℂ] H}

theorem weak_sandwich_eq (h : weakAlong F X x) (a b c d : H →L[ℂ] H)
    (he : ∀ᶠ i in (F : Filter J), a*X i*b = c*X i*d) : a*x*b = c*x*d := by
  ext u
  apply ext_inner_right ℂ
  intro w
  simp only [ContinuousLinearMap.mul_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right a,← ContinuousLinearMap.adjoint_inner_right c]
  apply tendsto_nhds_unique (h (b u) (a.adjoint w))
  refine (h (d u) (c.adjoint w)).congr' ?_
  filter_upwards [he] with i hi
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.mul_apply a,← ContinuousLinearMap.mul_apply c,
    ← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,hi]

omit [CompleteSpace H] in
theorem weak_right_fixed (h : weakAlong F X x) (a b : H →L[ℂ] H)
    (he : ∀ᶠ i in (F : Filter J), X i*a = b) : x*a = b := by
  ext u
  apply ext_inner_right ℂ
  intro w
  apply tendsto_nhds_unique (h (a u) w)
  refine (tendsto_const_nhds (x := ⟪b u,w⟫_ℂ)).congr' ?_
  filter_upwards [he] with i hi
  rw [← ContinuousLinearMap.mul_apply,hi]

theorem weak_adjoint_link (h : weakAlong F X x) :
    weakAlong F (fun i => star (X i)) (star x) := by
  intro u w
  simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  exact weak_flip h u w

end
end Entropy
