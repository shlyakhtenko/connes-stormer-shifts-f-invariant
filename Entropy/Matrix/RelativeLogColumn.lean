import Entropy.Matrix.RelativeOffset
import Entropy.Matrix.IntertwineCompact
import Entropy.Matrix.SpectralLogLimit

namespace Entropy
noncomputable section
open WithLp ClosedSubmodule Set
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1300000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def firstColumn : H →L[ℂ] WithLp 2 (H × K) :=
  (prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ H).prod (0 : H →L[ℂ] K))

def standardResolvent (T : StandardSubspace H) :=
  cfc (fun d : ℝ => (2:ℝ)⁻¹ * (d+1)) (tomitaOffset T)

theorem standard_resolvent_bounds (T : StandardSubspace H) [Nontrivial H] :
    0 ≤ standardResolvent T ∧ standardResolvent T ≤ 1 :=
  ⟨cfc_nonneg (fun d hd => by linarith [(abs_le.mp (arcSpec T hd)).1]),
   cfc_le_one _ _ (fun d hd => by linarith [(abs_le.mp (arcSpec T hd)).2])⟩

theorem standard_resolvent_eq (T : StandardSubspace H) :
    standardResolvent T = (2:ℝ)⁻¹ • (tomitaOffset T + 1) := by
  rw [standardResolvent, cfc_const_mul _ (fun d : ℝ => d+1) _ (by fun_prop),
    cfc_add_const 1 (fun d : ℝ => d) _ (by fun_prop) (offset_selfadjoint T), cfc_id' ℝ _ (offset_selfadjoint T), map_one]

attribute [local instance] vpGroup vpSpace
variable (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
  (S : StandardSubspace (WithLp 2 (H × ψ.GNS))) (hs : S.toClosedSubmodule = relativeTomitaGraph B v ψ)

include hs in
theorem relative_resolvent_column (x : H) :
    standardResolvent S (firstColumn x) = firstColumn (modularContraction B v ψ x) := by
  change standardResolvent S (toLp 2 (x,0)) = toLp 2 (modularContraction B v ψ x,0)
  rw [standard_resolvent_eq, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, relative_offset_first B v ψ S hs, ← toLp_add,
    Prod.mk_add_mk, sub_add_cancel, add_zero, ← toLp_smul, Prod.smul_mk, smul_zero,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem log_window_continuous (n : ℕ) :
    ContinuousOn (logWindow (logCut n) (1-logCut n)) (Icc 0 1) := by
  obtain ⟨ha,hb,hab⟩ := log_cut_bounds n
  have h (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      ContinuousOn (fun x => Real.log (spectralBlend s x)) (Icc 0 1) :=
    ContinuousOn.log (by unfold spectralBlend; fun_prop)
      (fun _ hx => (spectral_blend_pos hs hx).ne')
  exact (h _ ⟨ha.trans_le hab,hb⟩).sub (h _ ⟨ha,hab.trans_lt hb⟩)

include hs in
theorem relative_log_column [Nontrivial H] (n : ℕ) (x : H) :
    cfc (logWindow (logCut n) (1-logCut n)) (standardResolvent S) (firstColumn x) =
      firstColumn (modularLogApprox B v ψ n x) := by
  have ha := modular_contraction_bounds B v ψ
  have hb := standard_resolvent_bounds S
  exact cfc_intertwine_on _ _ firstColumn ha.1.isSelfAdjoint hb.1.isSelfAdjoint
    (relative_resolvent_column B v ψ S hs)
    (positive_contraction_spectrum _ ha.1 ha.2) (positive_contraction_spectrum _ hb.1 hb.2)
    (log_window_continuous n) x
end
end Entropy
