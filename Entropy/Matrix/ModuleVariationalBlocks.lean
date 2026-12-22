import Entropy.Matrix.ModuleVariationalEigen
import Entropy.Matrix.LocalEigen
import Entropy.Matrix.EigenProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
namespace Entropy
open VonNeumannAlgebra Filter Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ξ : H)

theorem module_eigen_reflection (r : ℝ) :
    ∃ U : H ≃ₗᵢ[ℂ] H, (∀ z, U (U z) = z) ∧
      ∀ t a, stateEigen B ξ t a → U (a ξ) = if t = r then a ξ else -(a ξ) := by
  classical
  let V := {u | ∃ a, stateEigen B ξ r a ∧ u = a ξ}
  let S := (Submodule.span ℂ V).topologicalClosure
  letI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨S.reflection,S.reflection_reflection,?_⟩
  intro t a ha
  split
  · next h =>
      subst t
      exact S.reflection_mem_subspace_eq_self
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,ha,rfl⟩))
  next h =>
    apply S.reflection_mem_subspace_orthogonalComplement_eq_neg
    intro v hv
    refine closure_minimal (s := (Submodule.span ℂ V : Set H))
      (t := {w | ⟪w,a ξ⟫_ℂ = 0}) ?_ (isClosed_eq (by fun_prop) continuous_const) hv
    intro w hw
    change ⟪w,a ξ⟫_ℂ = 0
    induction hw using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
    | smul _ _ _ hx => rw [inner_smul_left,hx,mul_zero]
    | mem _ hw => obtain ⟨b,hb,rfl⟩ := hw; exact eigen_orthogonal ξ B hb ha h

theorem module_eigen_blocks (x : H →L[ℂ] H) :
    ∃ y : H →L[ℂ] H, ∀ t a, stateEigen B ξ t a → ∀ s b, stateEigen B ξ s b →
      ⟪y (a ξ),b ξ⟫_ℂ = if t = s then ⟪x (a ξ),b ξ⟫_ℂ else 0 := by
  classical
  have hp (S : Finset ℝ) : ∃ y : H →L[ℂ] H, (∀ z, ‖y z‖ ≤ ‖x‖ * ‖z‖) ∧
      ∀ t a, stateEigen B ξ t a → ∀ s b, stateEigen B ξ s b →
      (t = s → ⟪y (a ξ),b ξ⟫_ℂ = ⟪x (a ξ),b ξ⟫_ℂ) ∧
      (t ≠ s → t ∈ S → ⟪y (a ξ),b ξ⟫_ℂ = 0) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨x,x.le_opNorm,by simp⟩
    | @insert r S _ ih =>
      obtain ⟨y,hy,he⟩ := ih
      obtain ⟨U,hi,hu⟩ := module_eigen_reflection B ξ r
      let u := U.toContinuousLinearEquiv.toContinuousLinearMap
      let z := (2:ℂ)⁻¹ • (y + u*y*u)
      have hz (v : H) : z v = (2:ℂ)⁻¹ • (y v + U (y (U v))) := rfl
      refine ⟨z,?_,?_⟩
      · intro v
        rw [hz,norm_smul,norm_inv,Complex.norm_ofNat]
        have h := hy (U v)
        rw [U.norm_map] at h
        have h' := norm_add_le (y v) (U (y (U v)))
        rw [U.norm_map] at h'
        linarith [hy v]
      intro t a ha s b hb
      have h := he t a ha s b hb
      have h' : ⟪U (y (U (a ξ))),b ξ⟫_ℂ = ⟪y (U (a ξ)),U (b ξ)⟫_ℂ := by
        rw [← U.inner_map_map (y (U (a ξ))) (U (b ξ)),hi]
      rw [hz,inner_smul_left,inner_add_left,h',hu t a ha,hu s b hb,
        map_inv₀,map_ofNat]
      constructor
      · intro e
        subst s
        split <;> simp only [map_neg,inner_neg_left,inner_neg_right,neg_neg,h.1 rfl] <;> ring
      intro hn hm
      rcases Finset.mem_insert.mp hm with e|e
      · subst t
        rw [if_pos rfl,if_neg (Ne.symm hn),inner_neg_right,add_neg_cancel,mul_zero]
      · split_ifs <;> simp [h.2 hn e]
  choose Y hy he using hp
  let F := Ultrafilter.of (atTop : Filter (Finset ℝ))
  obtain ⟨y,h⟩ := operator_cluster F Y (norm_nonneg x) hy
  refine ⟨y,?_⟩
  intro t a ha s b hb
  apply tendsto_nhds_unique (h (a ξ) (b ξ))
  apply tendsto_const_nhds.congr'
  apply Ultrafilter.of_le (atTop : Filter (Finset ℝ))
  filter_upwards [eventually_ge_atTop ({t} : Finset ℝ)] with S hS
  symm
  split
  · exact (he S t a ha s b hb).1 ‹_›
  · exact (he S t a ha s b hb).2 ‹_› (hS (Finset.mem_singleton_self _))
end
end Entropy
