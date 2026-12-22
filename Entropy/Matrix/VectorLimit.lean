import Entropy.Matrix.VectorInfimum

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
  (B : VonNeumannAlgebra H) {d : ℝ} (hd : 1 ≤ d)
  (hb : ∀ x ∈ B, ‖x u‖^2 ≤ d * ‖x v‖^2)

theorem vector_measurable :
    AEStronglyMeasurable (relativeKernel u B (vecForm v))
      (volume.restrict (Ioo (0:ℝ) 1)) := by
  have h : Monotone (fun t : ℝ => relativeInf u B (vecForm v) (max t 0)) := by
    intro a b hab
    exact le_vector_inf u v B fun x hx =>
      (vector_inf_le u v B (le_max_right a 0) x hx).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (max_le_max hab le_rfl) (sq_nonneg _)))
  have hm := h.measurable.comp (show Measurable (fun s : ℝ => (1-s)/s) by fun_prop)
  apply ((((show Measurable (fun _ : ℝ => (1 : ℝ)) from measurable_const).sub measurable_id).sub hm).div
    (measurable_id.mul ((show Measurable (fun _ : ℝ => (1 : ℝ)) from measurable_const).sub measurable_id))).aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have ht := div_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le
  simp only [Function.comp_apply,max_eq_left ht,relativeKernel,id_eq]

include hu hv hd hb in
theorem vector_bounds (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 ≤ relativeKernel u B (vecForm v) s ∧ relativeKernel u B (vecForm v) s ≤ logBound d s := by
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  have ht : 0 < (1-s)/s := by positivity
  have hd₀ : 0 < d := by linarith
  have hd' : 0 < 1 + (d-1)*s := by nlinarith
  unfold relativeKernel
  constructor
  · apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    apply (vector_inf_trial u v B hu ht.le 1 B.one_mem rfl zero_lt_one
      (by simp [hv])).trans
    rw [div_le_iff₀ (by positivity)]
    field_simp
    exact le_of_eq (by ring)
  · have hh : (1-s)/s / ((1-s)/s+d) ≤ relativeInf u B (vecForm v) ((1-s)/s) :=
      le_vector_inf u v B fun x hx => quadratic_floor hd₀ ht.le (adjoint_overlap u hu x)
        (hb (star x) (B.toStarSubalgebra.star_mem' hx))
    apply (div_le_div_of_nonneg_right (sub_le_sub_left hh (1-s))
      (show 0 ≤ s*(1-s) by positivity)).trans
    unfold logBound
    rw [show (1-s)/s+d = (1+(d-1)*s)/s by field_simp; ring,div_div_div_cancel_right₀ hp.ne']
    apply le_of_eq
    rw [div_eq_div_iff (mul_pos hp hq).ne' hd'.ne',sub_mul,div_mul_cancel₀ _ hd'.ne']
    ring

include hu hv hd hb in
theorem vector_limit {J : Type} [Nonempty J] [Preorder J] [IsDirectedOrder J]
    [IsCountablyGenerated (atTop : Filter J)]
    (A : J → VonNeumannAlgebra H) (ha : Monotone A) (hsup : sSup (range A) = B)
    (y : H →L[ℂ] H) (hy : y ∈ B) (he : y u = u) (hn : ‖star y v‖^2 = d⁻¹) :
    Tendsto (fun j => relativeIntegral u (A j) (vecForm v)) atTop (𝓝 (Real.log d)) := by
  have hl (j : J) : A j ≤ B := hsup ▸ le_sSup (mem_range_self j)
  rw [← log_bound_integral hd]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun j => relativeKernel u (A j) (vecForm v)) (f := logBound d)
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
  have eq : relativeKernel u B (vecForm v) s = logBound d s := by
    apply le_antisymm (vector_bounds u v hu hv B hd hb s hs).2
    have hd' : 0 < 1 + (d-1)*s := by nlinarith
    unfold relativeKernel logBound
    apply le_trans _ (div_le_div_of_nonneg_right
      (sub_le_sub_left (vector_inf_trial u v B hu ht.le y hy he hd₀ hn) (1-s))
      (show 0 ≤ s*(1-s) by positivity))
    rw [show (1-s)/s+d = (1+(d-1)*s)/s by field_simp; ring,div_div_div_cancel_right₀ hp.ne']
    apply le_of_eq
    symm
    rw [div_eq_div_iff (mul_pos hp hq).ne' hd'.ne',sub_mul,div_mul_cancel₀ _ hd'.ne']
    ring
  rw [← eq]
  exact (tendsto_const_nhds.sub (tendsto_atTop_isGLB hm hg)).div_const _

end
end Entropy
