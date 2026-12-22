import Entropy.Matrix.BoundedTomita

namespace Entropy
open ClosedSubmodule Complex Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

theorem real_commute_sqrt (T : H →L[ℂ] H) (B : H →L[ℝ] H) (ht : 0 ≤ T)
    (hb : ∀ x, T (B x) = B (T x)) (v : H) : CFC.sqrt T (B v) = B (CFC.sqrt T v) := by
  let P := fun A : H →L[ℂ] H => ∀ x, A (B x) = B (A x)
  suffices h : P (CFC.sqrt T) from h v
  rw [CFC.sqrt_eq_cfc,cfc_nnreal_eq_real ..]
  refine cfc_cases P T _ (by intro x; simp) ?_
  intro hf ha
  generalize (⟨_, hf.restrict⟩ : C(spectrum ℝ T, ℝ)) = f
  open scoped ContinuousFunctionalCalculus in
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    change P (cfcHom ha (algebraMap ℝ _ r))
    rw [AlgHomClass.commutes]
    intro x
    change r • B x = B (r • x)
    rw [map_smul]
  | id => rwa [cfcHom_id ha]
  | star_id => rwa [map_star,cfcHom_id,ha.star_eq]
  | add f g h k =>
    rw [map_add]
    intro x
    simp only [ContinuousLinearMap.add_apply,h x,k x,map_add]
  | mul f g h k =>
    rw [map_mul]
    intro x
    simp only [ContinuousLinearMap.mul_apply,k x]
    exact h _
  | frequently f h =>
    have hp : IsClosed {A | P A} := by
      simp only [P,Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)
    exact hp.closure_subset (mem_closure_of_frequently_of_tendsto h
      ((cfcHom_continuous ha).tendsto _))

end
end Entropy
