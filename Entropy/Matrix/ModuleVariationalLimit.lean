import Entropy.Matrix.ModuleLabelValue
import Entropy.Matrix.PartitionExchange

namespace Entropy
open ClosedSubmodule VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
attribute [local instance] vpGroup vpSpace
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
  (B : VonNeumannAlgebra H) {d : ℝ} (hd : 1 ≤ d)
  (hb : ∀ x ∈ B, ‖x u‖^2 ≤ d * ‖x v‖^2)

include hu hv hd hb in
theorem module_vector_araki :
    HasArakiValue B u (vectorPositive B v) (relativeIntegral u B (vecForm v)) := by
  have hi : IntegrableOn (relativeKernel u B (vecForm v)) (Ioo (0:ℝ) 1) := by
    apply Integrable.mono' ((log_bound_integrable hd).mono_set Ioo_subset_Icc_self)
      (vector_measurable u v B)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    obtain ⟨hp,hq⟩ := vector_bounds u v hu hv B hd hb s hs
    rwa [Real.norm_eq_abs,abs_of_nonneg hp]
  obtain ⟨hm,he⟩ := modular_log_integral_eq B u (vectorPositive B v) hu (vecForm v)
    (fun _ => rfl) hi
  exact (araki_value_iff B u _ hu hm _).mpr he.symm

include hu hv hd hb in
theorem module_vector_limit {J : Type} [Nonempty J] [Preorder J] [IsDirectedOrder J]
    [IsCountablyGenerated (atTop : Filter J)]
    (A : J → VonNeumannAlgebra H) (ha : Monotone A) (hsup : sSup (range A) = B)
    : Tendsto (fun j => relativeIntegral u (A j) (vecForm v)) atTop
        (𝓝 (relativeIntegral u B (vecForm v))) := by
  have hl (j : J) : A j ≤ B := hsup ▸ le_sSup (mem_range_self j)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun j => relativeKernel u (A j) (vecForm v)) (f := relativeKernel u B (vecForm v))
    (μ := volume.restrict (Ioo (0:ℝ) 1)) (logBound d)
    (Eventually.of_forall fun j => vector_measurable u v (A j))
    (Eventually.of_forall fun j => ?_)
    ((log_bound_integrable hd).mono_set Ioo_subset_Icc_self) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    obtain ⟨hp,hq⟩ := vector_bounds u v hu hv (A j) hd (fun x hx => hb x (hl j hx)) s hs
    rwa [Real.norm_eq_abs,abs_of_nonneg hp]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  have ht : 0 < (1-s)/s := by positivity
  have hd₀ : 0 < d := by linarith
  have hdir : DirectedOn (· ≤ ·) (range A) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨k,hi,hj⟩ := exists_ge_ge i j
    exact ⟨_,mem_range_self k,ha hi,ha hj⟩
  have hg := vector_inf_directed u v ht.le (range A) (range_nonempty A) hdir
  rw [hsup,← range_comp] at hg
  have hm : Antitone (fun j => relativeInf u (A j) (vecForm v) ((1-s)/s)) :=
    fun i j hij => le_vector_inf u v _ fun x hx => vector_inf_le u v _ ht.le x (ha hij hx)
  exact (tendsto_const_nhds.sub (tendsto_atTop_isGLB hm hg)).div_const _

theorem module_vector_compression {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (j : H →ₗᵢ[ℂ] K) (M : VonNeumannAlgebra K)
    (hi : ∀ x ∈ B, ∃ y ∈ M, (∀ a, y (j a) = j (x a)) ∧ (∀ a, star y (j a) = j (star x a)))
    (he : ∀ y ∈ M, ∃ x ∈ B, ∀ a b, ⟪j a,y (j b)⟫_ℂ = ⟪a,x b⟫_ℂ) :
    relativeIntegral (j u) M (vecForm (j v)) = relativeIntegral u B (vecForm v) := by
  have h (t : ℝ) (ht : 0 ≤ t) :
      relativeInf (j u) M (vecForm (j v)) t = relativeInf u B (vecForm v) t := by
    apply le_antisymm
    · apply le_vector_inf
      intro x hx
      obtain ⟨y,hy,h₁,h₂⟩ := hi x hx
      simpa only [h₁,h₂,← map_sub,j.norm_map] using vector_inf_le (j u) (j v) M ht y hy
    apply le_vector_inf
    intro y hy
    obtain ⟨x,hx,ha⟩ := he y hy
    have aux (z : H) (w : K) (hw : ∀ a, ⟪j a,w⟫_ℂ = ⟪a,z⟫_ℂ) : ‖z‖^2 ≤ ‖w‖^2 := by
      have hh := sq_nonneg ‖j z - w‖
      rw [norm_sub_sq_real,j.norm_map,inner_real_eq_re_inner,hw] at hh
      have hz : (⟪z,z⟫_ℂ).re = ‖z‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
      change 0 ≤ ‖z‖^2 - 2 * (⟪z,z⟫_ℂ).re + ‖w‖^2 at hh
      linarith
    apply (vector_inf_le u v B ht x hx).trans
    refine add_le_add (aux _ _ ?_) (mul_le_mul_of_nonneg_left (aux _ _ ?_) ht)
    · intro a
      rw [inner_sub_right,inner_sub_right,j.inner_map_map,ha]
    intro a
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm,ha,inner_conj_symm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  rw [relativeKernel,relativeKernel,h _ (div_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le)]
end
end Entropy
