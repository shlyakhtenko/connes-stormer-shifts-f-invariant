import Entropy.Matrix.VectorForms
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace Entropy
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 800000
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H)

attribute [local instance] vpGroup vpSpace

local notation "B" => N.toStarSubalgebra

def opEvaluation : B →ₗ[ℂ] StrongDual ℂ (vectorSpacePredual N) where
  toFun a := (ContinuousLinearMap.apply ℂ ℂ a).comp (vectorSpacePredual N).subtypeL
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro f
    exact map_add f.val a b
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro f
    exact map_smul f.val c a

theorem opEvaluation_vector (a : B) (x y : H) :
    opEvaluation N a (preVector N x y) = ⟪x,a.val y⟫_ℂ := rfl

theorem opEvaluation_injective : Function.Injective (opEvaluation N) := by
  intro a b h
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  exact congrArg (fun f : StrongDual ℂ (vectorSpacePredual N) => f (preVector N x y)) h

theorem vector_ext (F L : StrongDual ℂ (vectorSpacePredual N))
    (h : ∀ x y, F (preVector N x y) = L (preVector N x y)) : F = L := by
  obtain ⟨f,hf,_⟩ := exists_extension_norm_eq (vectorSpacePredual N) F
  obtain ⟨l,hl,_⟩ := exists_extension_norm_eq (vectorSpacePredual N) L
  apply ContinuousLinearMap.ext
  intro a
  rw [← hf,← hl]
  apply closure_minimal _ (isClosed_eq f.continuous l.continuous) a.property
  intro w hw
  change f w = l w
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨x,y⟩,rfl⟩ := hv
    exact (hf (preVector N x y)).trans ((h x y).trans (hl (preVector N x y)).symm)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul c x _ hx => rw [map_smul,map_smul,hx]

theorem vector_represent (F : StrongDual ℂ (vectorSpacePredual N)) :
    ∃ a : B, opEvaluation N a = F ∧ ‖a‖ ≤ ‖F‖ := by
  refine ⟨⟨(rieszOp N F).adjoint,vector_operator_mem N F⟩,?_,?_⟩
  · apply vector_ext
    exact vector_operator N F
  · change ‖(rieszOp N F).adjoint‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (vectorRiesz_norm N F)

theorem opEvaluation_norm (a : B) : ‖opEvaluation N a‖ = ‖a‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    rw [mul_comm]
    exact f.val.le_opNorm a
  · obtain ⟨b,hb,h⟩ := vector_represent N (opEvaluation N a)
    rwa [opEvaluation_injective N hb] at h

def concretePredual : StrongDual ℂ (vectorSpacePredual N) ≃ₗᵢ[ℂ] B :=
  LinearIsometryEquiv.symm {
    toLinearEquiv := LinearEquiv.ofBijective (opEvaluation N)
      ⟨opEvaluation_injective N,fun F => by
        obtain ⟨a,ha,_⟩ := vector_represent N F
        exact ⟨a,ha⟩⟩
    norm_map' := opEvaluation_norm N }

theorem concrete_normal (x y : H) :
    ∃ w : vectorSpacePredual N, ∀ a : B, ⟪x,a.val y⟫_ℂ = (concretePredual N).symm a w :=
  ⟨preVector N x y,fun _ => rfl⟩

end
end Entropy
