import Entropy.Matrix.TraceTripleRate

namespace Entropy
open WithLp ClosedSubmodule Complex
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 900000
variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (J : WithLp 2 (H × K) →L[ℂ] L) (G : ClosedSubmodule ℝ (WithLp 2 (H × K)))
  (W : StandardSubspace L)

def preservesGraph : Prop :=
  (∀ x ∈ G, J x ∈ W.toClosedSubmodule) ∧
  (∀ y ∈ W.toClosedSubmodule, ContinuousLinearMap.adjoint J y ∈ G)

theorem graph_project_transfer (h : preservesGraph J G W) (x : WithLp 2 (H × K)) :
    realProj W.toClosedSubmodule (J x) = J (realProj G x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h.1 _ (G.toSubmodule.starProjection_apply_mem x)) ?_
  intro y hy
  rw [← map_sub,inner_real_eq_re_inner,← ContinuousLinearMap.adjoint_inner_right,
    ← inner_real_eq_re_inner]
  exact G.toSubmodule.starProjection_inner_eq_zero x _ (h.2 y hy)

theorem graph_project_i_transfer (h : preservesGraph J G W) (x : WithLp 2 (H × K)) :
    realProj W.toClosedSubmodule.mulI (J x) = J (realProj G.mulI x) := by
  have he : x = I • ((-I) • x) := by rw [smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]
  conv => lhs; rw [he,map_smul,proj_rotate,graph_project_transfer J G W h]
  rw [← map_smul,← proj_rotate,← he]

theorem graph_offset_transfer (h : preservesGraph J G W) (hg : conjugateGraph G) (x : H) :
    tomitaOffset W (J (toLp 2 (x,0))) =
      J (toLp 2 (graphContraction G x + graphContraction G x - x,0)) := by
  change realProj W.toClosedSubmodule (J (toLp 2 (x,0))) +
    realProj W.toClosedSubmodule.mulI (J (toLp 2 (x,0))) - J (toLp 2 (x,0)) = _
  rw [graph_project_transfer J G W h,graph_project_i_transfer J G W h,
    ← map_add,← map_sub,graph_project_reflect G hg,graph_contraction_first]
  exact congrArg J (congrArg (toLp 2) (Prod.ext rfl ((show
    (realProj G (toLp 2 (x,0))).snd + -(realProj G (toLp 2 (x,0))).snd - 0 = 0 by simp))))

theorem graph_resolvent_transfer (h : preservesGraph J G W) (hg : conjugateGraph G) (x : H) :
    standardResolvent W (J (firstColumn x)) = J (firstColumn (graphContraction G x)) := by
  change standardResolvent W (J (toLp 2 (x,0))) = J (toLp 2 (graphContraction G x,0))
  rw [standard_resolvent_eq,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,graph_offset_transfer J G W h hg,← map_add,
    ← toLp_add,Prod.mk_add_mk,sub_add_cancel,add_zero,← Complex.coe_smul,← map_smul,
    Complex.coe_smul,← toLp_smul,Prod.smul_mk,smul_zero,← two_smul ℝ,
    inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
theorem graph_absolute_transfer (h : preservesGraph J G W) (hg : conjugateGraph G)
    (v : H) (w e : K) (hm : toLp 2 (v,w) ∈ G)
    (he : ∀ x y, toLp 2 (x,y) ∈ G → ⟪v,x⟫_ℝ = ⟪e,y⟫_ℝ) :
    ∃ z, tomitaAbsolute W z = J (firstColumn v) := by
  let a := toLp 2 ((0:H),w+e)
  have hp : realProj G a = toLp 2 (v,w) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm fun u hu => ?_
    change ⟪(0:H)-v,u.fst⟫_ℝ + ⟪w+e-w,u.snd⟫_ℝ = 0
    rw [zero_sub, inner_neg_left, add_sub_cancel_left, he u.fst u.snd hu, neg_add_cancel]
  have hn : toLp 2 (-v,w) ∈ G.mulI := by
    simpa only [← toLp_neg, Prod.neg_mk, neg_neg] using (G.mulI).neg_mem (graph_reflect_mem G hg hm)
  have hq : realProj G.mulI a = toLp 2 (-v,w) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hn fun u hu => ?_
    change ⟪(0:H)- -v,u.fst⟫_ℝ + ⟪w+e-w,u.snd⟫_ℝ = 0
    rw [zero_sub, neg_neg, add_sub_cancel_left, he u.fst (-u.snd) (graph_reflect_back G hg hu),
      inner_neg_right, neg_add_cancel]
  have hd : tomitaDifference W (J a) = J (firstColumn v) + J (firstColumn v) := by
    change realProj W.toClosedSubmodule (J a) - realProj W.toClosedSubmodule.mulI (J a) =
      J (toLp 2 (v,0)) + J (toLp 2 (v,0))
    rw [graph_project_transfer J G W h, graph_project_i_transfer J G W h,
      hp,hq,← map_sub,← map_add,← toLp_sub,← toLp_add,Prod.mk_sub_mk,Prod.mk_add_mk,
      sub_neg_eq_add,sub_self,add_zero]
  exact ⟨(2:ℝ)⁻¹ • polarJ W (J a), by
    rw [← Complex.coe_smul,map_smul,absolute_polar_apply,hd,Complex.coe_smul,
      ← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]⟩
end
end Entropy
