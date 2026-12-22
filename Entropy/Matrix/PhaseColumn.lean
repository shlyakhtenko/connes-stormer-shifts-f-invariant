import Entropy.Matrix.RelativeLogColumn

namespace Entropy
open Set WithLp ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial H] [Nontrivial K] (S : StandardSubspace H) (T : StandardSubspace K)
  (J : H →L[ℂ] K) (hj : ∀ x, tomitaOffset T (J x) = J (tomitaOffset S x))

include hj in
theorem phase_regularized_intertwine (r : ℝ) (x : H) :
    phaseRegularized T r (J x) = J (phaseRegularized S r x) := by
  have h (f : ℝ → ℝ) (hf : Continuous f) :
      cfc f (tomitaOffset T) (J x) = J (cfc f (tomitaOffset S) x) :=
    cfc_intertwine_on _ _ J (offset_selfadjoint S) (offset_selfadjoint T) hj
      (s := Icc (-1:ℝ) 1) (fun _ hx => abs_le.mp (arcSpec S hx))
      (fun _ hx => abs_le.mp (arcSpec T hx)) hf.continuousOn x
  simp only [phaseRegularized, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    map_add, map_smul]
  exact congrArg₂ (· + ·) (h _ (Complex.continuous_re.comp (phaseDamped_cont r)))
    (congrArg (Complex.I • ·) (h _ (Complex.continuous_im.comp (phaseDamped_cont r))))

include hj in
theorem modular_phase_intertwine (r : ℝ) (x : H) :
    modularPhase T r (J x) = J (modularPhase S r x) := by
  refine (dense_offset_test S).induction_on
    (p := fun y => modularPhase T r (J y) = J (modularPhase S r y)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  have h := phase_regularized_intertwine S T J hj 0 y
  rw [phaseRegularized_zero, phaseRegularized_zero] at h
  rw [← h, modularPhase_apply, modularPhase_apply, phase_regularized_intertwine S T J hj]
section Column
variable (W : StandardSubspace (WithLp 2 (H × K))) (hg : conjugateGraph W.toClosedSubmodule)

def columnProjection : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  firstColumn.comp (fstL 2 ℂ H K)

omit [Nontrivial H] [Nontrivial K] [CompleteSpace H] [CompleteSpace K] in
theorem column_inner (x : WithLp 2 (H × K)) (y : H) :
    ⟪x,firstColumn y⟫_ℂ = ⟪x.fst,y⟫_ℂ := by
  change ⟪x,toLp 2 (y,(0:K))⟫_ℂ = _
  simp only [prod_inner_apply, inner_zero_right, add_zero]
  rfl

include hg in
omit [Nontrivial H] [Nontrivial K] in
theorem graph_column_offset (x : WithLp 2 (H × K)) :
    tomitaOffset W (columnProjection x) = columnProjection (tomitaOffset W x) := by
  have h (a : H) : tomitaOffset W (firstColumn a) =
      firstColumn (tomitaOffset W (firstColumn a)).fst := by
    change tomitaOffset W (toLp 2 (a,0)) = firstColumn (tomitaOffset W (toLp 2 (a,0))).fst
    rw [graph_offset_first W.toClosedSubmodule W rfl hg]
    rfl
  change tomitaOffset W (firstColumn x.fst) = firstColumn (tomitaOffset W x).fst
  rw [h]
  apply congrArg firstColumn
  apply ext_inner_right ℂ
  intro y
  rw [← column_inner, offset_symmetric, h y, column_inner,
    ← column_inner (tomitaOffset W x) y, offset_symmetric, h y, column_inner]
  rfl

include hg in
omit [Nontrivial K] in
theorem graph_column_phase (r : ℝ) (a : H) :
    modularPhase W r (firstColumn a) =
      firstColumn (modularPhase W r (firstColumn a)).fst :=
  modular_phase_intertwine W W columnProjection (graph_column_offset W hg) r (firstColumn a)
end Column
end
end Entropy
