import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Entropy.Matrix.GramUnitary

namespace Entropy
open UniformSpace
open scoped InnerProductSpace TensorProduct
noncomputable section
set_option maxHeartbeats 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem continuous_tensor_left (v : F) :
    Continuous (fun u : E => u ⊗ₜ[ℂ] v) :=
  (((TensorProduct.mk ℂ E F).flip v).mkContinuous ‖v‖
    (fun u => by change ‖u ⊗ₜ[ℂ] v‖ ≤ _; rw [TensorProduct.norm_tmul,mul_comm])).continuous

theorem continuous_tensor_right (u : E) :
    Continuous (fun v : F => u ⊗ₜ[ℂ] v) :=
  ((TensorProduct.mk ℂ E F u).mkContinuous ‖u‖
    (fun v => by change ‖u ⊗ₜ[ℂ] v‖ ≤ _; rw [TensorProduct.norm_tmul])).continuous

theorem dense_tensor_span {I J : Type} (x : I → E) (y : J → F)
    (hx : DenseRange x) (hy : DenseRange y) :
    Dense (Submodule.span ℂ (Set.range (fun i : I × J =>
      (↑(x i.1 ⊗ₜ[ℂ] y i.2) : Completion (E ⊗[ℂ] F)))) : Set (Completion (E ⊗[ℂ] F))) := by
  let D := (Submodule.span ℂ (Set.range (fun i : I × J =>
      (↑(x i.1 ⊗ₜ[ℂ] y i.2) : Completion (E ⊗[ℂ] F))))).topologicalClosure
  have hd : IsClosed (D : Set (Completion (E ⊗[ℂ] F))) := isClosed_closure
  have hc := Completion.continuous_coe (E ⊗[ℂ] F)
  intro w
  change w ∈ D
  refine Completion.induction_on w hd (fun t => ?_)
  induction t using TensorProduct.induction_on with
  | zero => rw [Completion.coe_zero]; exact D.zero_mem
  | add a b ha hb => rw [Completion.coe_add]; exact D.add_mem ha hb
  | tmul u v =>
    refine hx.induction_on u (hd.preimage (hc.comp (continuous_tensor_left v))) (fun i => ?_)
    refine hy.induction_on v (hd.preimage (hc.comp (continuous_tensor_right (x i)))) (fun j => ?_)
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i,j),rfl⟩)

end
end Entropy
