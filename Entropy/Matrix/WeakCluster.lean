import Entropy.Matrix.CentralEigen

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open InnerProductSpace
variable {J : Type} (F : Ultrafilter J)

theorem bounded_weak_limit (u : J → H) {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, ‖u j‖ ≤ c) :
    ∃ z : H, ‖z‖ ≤ c ∧ ∀ y : H, Tendsto (fun j => ⟪u j,y⟫_ℂ) (F : Filter J) (𝓝 ⟪z,y⟫_ℂ) := by
  have he (y : H) : ∃ a : ℂ, ‖a‖ ≤ c * ‖y‖ ∧
      Tendsto (fun j => ⟪u j,y⟫_ℂ) (F : Filter J) (𝓝 a) := by
    let f := fun j => ⟪u j,y⟫_ℂ
    have hm : Metric.closedBall (0 : ℂ) (c * ‖y‖) ∈ F.map f := by
      change ∀ᶠ j in (F : Filter J), f j ∈ Metric.closedBall (0 : ℂ) (c * ‖y‖)
      refine Eventually.of_forall fun j => ?_
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h j) (norm_nonneg _))
    obtain ⟨a,ha,ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
    rw [Metric.mem_closedBall,dist_zero_right] at ha
    exact ⟨a,ha,ht⟩
  choose a ha ht using he
  let l : H →ₗ[ℂ] ℂ := {
    toFun := a
    map_add' := fun x y => tendsto_nhds_unique (ht (x+y))
      (by simpa only [inner_add_right] using (ht x).add (ht y))
    map_smul' := fun b x => tendsto_nhds_unique (ht (b • x))
      (by simpa only [inner_smul_right,RingHom.id_apply,smul_eq_mul] using (ht x).const_mul b) }
  let L := l.mkContinuous c ha
  refine ⟨(toDual ℂ H).symm L,?_,fun y => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact L.opNorm_le_bound hc ha
  rw [toDual_symm_apply]
  exact ht y

def weakAlong (X : J → H →L[ℂ] H) (x : H →L[ℂ] H) :=
  ∀ u v : H, Tendsto (fun j => ⟪X j u,v⟫_ℂ) (F : Filter J) (𝓝 ⟪x u,v⟫_ℂ)

theorem operator_cluster (X : J → H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j u, ‖X j u‖ ≤ c * ‖u‖) :
    ∃ x : H →L[ℂ] H, weakAlong F X x := by
  choose z hz ht using fun u => bounded_weak_limit F (fun j => X j u)
    (mul_nonneg hc (norm_nonneg u)) (fun j => h j u)
  let l : H →ₗ[ℂ] H := {
    toFun := z
    map_add' := by
      intro a b
      apply ext_inner_right ℂ
      intro v
      rw [inner_add_left]
      exact tendsto_nhds_unique (ht (a+b) v)
        (by simpa only [map_add,inner_add_left] using (ht a v).add (ht b v))
    map_smul' := by
      intro b a
      apply ext_inner_right ℂ
      intro v
      rw [RingHom.id_apply,inner_smul_left]
      exact tendsto_nhds_unique (ht (b • a) v)
        (by simpa only [map_smul,inner_smul_left] using (ht a v).const_mul (starRingEnd ℂ b)) }
  exact ⟨l.mkContinuous c hz,ht⟩

end
end Entropy
