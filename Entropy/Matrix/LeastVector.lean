import Entropy.Matrix.WeakEigen
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

namespace Entropy
open Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem least_vector (S : Set H) (hne : S.Nonempty) (hc : Convex ℝ S) :
    ∃ x ∈ closure S, ∀ y ∈ closure S, ‖y‖ = ‖x‖ → y = x := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  obtain ⟨x,hx,he⟩ := exists_norm_eq_iInf_of_complete_convex hne.closure
    isClosed_closure.isComplete hc.closure 0
  refine ⟨x,hx,fun y hy hyx => ?_⟩
  have hmin (z) (hz : z ∈ closure S) : ‖x‖ ≤ ‖z‖ := by
    have h := he.le.trans (ciInf_le
      (show BddBelow (Set.range (fun a : closure S => ‖(0:H)-a.val‖)) from
        ⟨0,Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩) ⟨z,hz⟩)
    simpa using h
  by_contra h
  have hm : (1/2 : ℝ) • (y+x) ∈ closure S := by
    rw [smul_add]
    exact hc.closure hy hx (by norm_num) (by norm_num) (by norm_num)
  have hmid := hmin _ hm
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hmid
  have hsq := sq_le_sq₀ (norm_nonneg x) (by positivity : 0 ≤ (1/2:ℝ) * ‖y+x‖)
  have heq := parallelogram_law_with_norm ℝ y x
  rw [hyx] at heq
  nlinarith [hsq.mpr hmid, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))]

theorem eigen_cluster_vector (M : VonNeumannAlgebra H) (ξ : H) (t : ℝ)
    (S : Set (H →L[ℂ] H)) (c : ℝ) (hc : 0 ≤ c)
    (hs : ∀ a ∈ S, stateEigen M ξ t a ∧ ‖a‖ ≤ c)
    (y : H) (hy : y ∈ closure ((fun a : H →L[ℂ] H => a ξ) '' S)) :
    ∃ a, stateEigen M ξ t a ∧ a ξ = y := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hy
  choose X hm he using hu
  let F := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨a,ha⟩ := operator_cluster F X hc (fun i w => ((X i).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hs _ (hm i)).2 (norm_nonneg w)))
  refine ⟨a,weak_eigen M ξ ha (fun i => (hs _ (hm i)).1),?_⟩
  apply ext_inner_right ℂ
  intro z
  apply tendsto_nhds_unique (ha ξ z)
  have h : Tendsto (fun i => X i ξ) (F : Filter ℕ) (𝓝 y) :=
    (ht.mono_left (Ultrafilter.of_le _)).congr fun i => (he i).symm
  exact h.inner tendsto_const_nhds

end
end Entropy
