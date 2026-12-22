import Entropy.Matrix.InducedRepresentation

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 80000
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (N : VonNeumannAlgebra H) (W : I → H →L[ℂ] K)

attribute [local instance] vpGroup vpSpace
variable (hc : ∀ i j, (W i).adjoint.comp (W j) ∈ N.commutant)
  (hd : DenseRange (inducedSum N W 1))

include hc hd in
theorem induced_normal (x y : K) :
    ∃ w : vectorSpacePredual N, ∀ a : N.toStarSubalgebra,
      ⟪x,inducedHom N W hc hd a y⟫_ℂ = (concretePredual N).symm a w := by
  let π := inducedHom N W hc hd
  let L (z : K) : N.toStarSubalgebra →ₗ[ℂ] ℂ := {
    toFun a := ⟪x,π a z⟫_ℂ
    map_add' a b := by rw [map_add,ContinuousLinearMap.add_apply,inner_add_right]
    map_smul' c a := by rw [map_smul,ContinuousLinearMap.smul_apply,inner_smul_right,smul_eq_mul,RingHom.id_apply] }
  have hb (z : K) (a : N.toStarSubalgebra) : ‖L z a‖ ≤ ‖x‖ * ‖z‖ * ‖a‖ := by
    have h : ‖π a z‖ ≤ ‖a‖ * ‖z‖ :=
      LinearMap.norm_extendOfNorm_apply_le hd _ (induced_bound N W hc a) z
    refine (norm_inner_le_norm x (π a z)).trans ?_
    rw [mul_assoc,mul_comm ‖z‖]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  let F : K →ₗ[ℂ] StrongDual ℂ N.toStarSubalgebra := {
    toFun z := (L z).mkContinuous _ (hb z)
    map_add' z t := by
      apply ContinuousLinearMap.ext
      intro a
      change ⟪x,π a (z+t)⟫_ℂ = ⟪x,π a z⟫_ℂ + ⟪x,π a t⟫_ℂ
      rw [map_add,inner_add_right]
    map_smul' c z := by
      apply ContinuousLinearMap.ext
      intro a
      change ⟪x,π a (c • z)⟫_ℂ = c • ⟪x,π a z⟫_ℂ
      rw [map_smul,inner_smul_right,smul_eq_mul] }
  have hF : Continuous F := (F.mkContinuous ‖x‖ (fun z =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hb z))).continuous
  suffices h : F y ∈ vectorSpacePredual N from ⟨⟨F y,h⟩,fun _ => rfl⟩
  refine induced_induction N W hd (P := fun z => F z ∈ vectorSpacePredual N)
    ((Submodule.isClosed_topologicalClosure _).preimage hF) (by simp)
    (fun z t hz ht => by simp only [map_add]; exact Submodule.add_mem _ hz ht)
    (fun c z hz => by simp only [map_smul]; exact Submodule.smul_mem _ c hz) ?_ y
  intro i z
  have he : F (W i z) = vectorForm N ((W i).adjoint x) z := by
    apply ContinuousLinearMap.ext
    intro a
    change ⟪x,inducedOperator N W a (W i z)⟫_ℂ = ⟪(W i).adjoint x,a.val z⟫_ℂ
    rw [induced_apply N W hc hd,ContinuousLinearMap.adjoint_inner_left]
  rw [he]
  exact (preVector N ((W i).adjoint x) z).property

end
end Entropy
