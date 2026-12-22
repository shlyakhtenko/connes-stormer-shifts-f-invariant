import Entropy.Matrix.PolarFixed
import Entropy.Matrix.RealCommute
import Entropy.Matrix.SignApproximation
import Entropy.Matrix.LeastVector

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

def realBallImage (r : ℂ) : Set H :=
  {w | ∃ a ∈ M, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧ realProj (realOrbit M ξ) (r • a ξ) = w}

theorem real_ball_cluster (r : ℂ) {w : H} (hw : w ∈ closure (realBallImage M ξ r)) :
    w ∈ realBallImage M ξ r := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hw
  change ∀ i, ∃ a ∈ M, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧ realProj (realOrbit M ξ) (r • a ξ) = u i at hu
  choose X hm hsa hn he using hu
  let F := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨a,ha⟩ := operator_cluster F X zero_le_one (fun i v => ((X i).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hn i) (norm_nonneg v)))
  refine ⟨a,weak_vn_mem M ha hm,?_,?_,?_⟩
  · change star a = a
    ext v
    apply ext_inner_right ℂ
    intro z
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
    apply tendsto_nhds_unique (weak_flip ha v z)
    refine (ha v z).congr fun i => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      (hsa i).star_eq]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    have hl := (ha v (a v)).norm
    have hh : ‖⟪a v,a v⟫_ℂ‖ ≤ 1 * ‖v‖ * ‖a v‖ := by
      refine le_of_tendsto hl (Eventually.of_forall fun i => ?_)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((X i).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hn i) (norm_nonneg _)))
        (norm_nonneg _))
    rw [inner_self_eq_norm_sq_to_K] at hh
    change ‖(‖a v‖ : ℂ)^2‖ ≤ _ at hh
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hh
    nlinarith [norm_nonneg v,norm_nonneg (a v)]
  apply ext_inner_right ℝ
  intro z
  have hv : Tendsto (fun i => realProj (realOrbit M ξ) (r • X i ξ)) (F : Filter ℕ) (𝓝 w) :=
    (ht.mono_left (Ultrafilter.of_le _)).congr fun i => (he i).symm
  apply tendsto_nhds_unique _ (hv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z)))
  simp only [realProj,Submodule.inner_starProjection_left_eq_right,inner_real_eq_re_inner,inner_smul_left]
  exact (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.mul (ha ξ _))

theorem real_ball_convex (r : ℂ) : Convex ℝ (realBallImage M ξ r) := by
  rintro _ ⟨a,ha,hsa,hn,rfl⟩ _ ⟨b,hb,hsb,hn',rfl⟩ p q hp hq hpq
  refine ⟨p • a + q • b,M.toStarSubalgebra.add_mem (vn_real_smul M ha p)
    (vn_real_smul M hb q),?_,?_,?_⟩
  · exact (IsSelfAdjoint.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint p) hsa).add
      (IsSelfAdjoint.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint q) hsb)
  · apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hq]
    nlinarith
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    smul_add,smul_comm r p,smul_comm r q,map_add,map_smul _ p,map_smul _ q]

end
end Entropy
