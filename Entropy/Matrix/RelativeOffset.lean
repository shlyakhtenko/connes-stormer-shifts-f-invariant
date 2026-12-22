import Entropy.Matrix.ModularContraction
import Entropy.Matrix.BoundedModularInvariance

namespace Entropy
noncomputable section
open WithLp ClosedSubmodule Complex
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1000000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (G : ClosedSubmodule ℝ (WithLp 2 (H × K)))

def conjugateGraph : Prop := ∀ x y, toLp 2 (x,y) ∈ G → toLp 2 (I • x, (-I) • y) ∈ G

omit [CompleteSpace H] [CompleteSpace K] in
theorem graph_reflect_mem (h : conjugateGraph G) {x : H} {y : K}
    (hx : toLp 2 (x,y) ∈ G) : toLp 2 (x,-y) ∈ G.mulI := by
  simpa only [mem_mapEquiv_iff, scalarSMulCLE_symm_apply, Units.smul_def,
    Units.val_inv_eq_inv_val, val_UnitI, inv_I, ← toLp_smul, Prod.smul_mk,
    smul_neg, neg_smul, neg_neg, ← WithLp.toLp_neg, Prod.neg_mk] using G.neg_mem (h x y hx)

omit [CompleteSpace H] [CompleteSpace K] in
theorem graph_reflect_back (h : conjugateGraph G) {x : H} {y : K}
    (hx : toLp 2 (x,y) ∈ G.mulI) : toLp 2 (x,-y) ∈ G := by
  simpa only [smul_smul, neg_mul, mul_neg, smul_neg, I_mul_I, neg_neg, one_smul, neg_smul]
    using h ((-I) • x) ((-I) • y) (by
      simpa only [mem_mapEquiv_iff, scalarSMulCLE_symm_apply, Units.smul_def,
        Units.val_inv_eq_inv_val, val_UnitI, inv_I] using hx)

theorem graph_project_reflect (h : conjugateGraph G) (x : H) :
    realProj G.mulI (toLp 2 (x,0)) =
      toLp 2 ((realProj G (toLp 2 (x,0))).fst, -(realProj G (toLp 2 (x,0))).snd) :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (graph_reflect_mem G h (G.toSubmodule.starProjection_apply_mem (toLp 2 (x,0))))
    (fun w hw => by
      simpa only [prod_inner_apply, ofLp_sub, ofLp_toLp, Prod.fst_sub, Prod.snd_sub,
        zero_sub, inner_neg_left, inner_neg_right, neg_neg, realProj] using
        G.toSubmodule.starProjection_inner_eq_zero (toLp 2 (x,0))
          (toLp 2 (w.fst,-w.snd)) (graph_reflect_back G h hw))

omit [CompleteSpace H] [CompleteSpace K] in
theorem graph_scale_one : scaledRelation G 1 = G :=
  SetLike.ext fun w => by
    change toLp 2 (w.fst,(Real.sqrt 1)⁻¹ • w.snd) ∈ G ↔ w ∈ G
    simp
    rfl

theorem graph_contraction_first (x : H) :
    graphContraction G x = (realProj G (toLp 2 (x,0))).fst := by
  simp only [graph_contraction_apply, graphResolvent, graphProjection, graph_scale_one, realProj]

theorem graph_offset_first (S : StandardSubspace (WithLp 2 (H × K)))
    (hs : S.toClosedSubmodule = G) (h : conjugateGraph G) (x : H) :
    tomitaOffset S (toLp 2 (x,0)) =
      toLp 2 (graphContraction G x + graphContraction G x - x,0) := by
  change realProj S.toClosedSubmodule (toLp 2 (x,0)) +
    realProj S.toClosedSubmodule.mulI (toLp 2 (x,0)) - toLp 2 (x,0) = _
  rw [hs, graph_project_reflect G h, graph_contraction_first]
  exact congrArg (toLp 2) (Prod.ext rfl ((show
    (realProj G (toLp 2 (x,0))).snd + -(realProj G (toLp 2 (x,0))).snd - 0 = 0 by simp)))

attribute [local instance] vpGroup vpSpace
variable (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)

theorem relative_offset_first (S : StandardSubspace (WithLp 2 (H × ψ.GNS)))
    (hs : S.toClosedSubmodule = relativeTomitaGraph B v ψ) (x : H) :
    tomitaOffset S (toLp 2 (x,0)) =
      toLp 2 (modularContraction B v ψ x + modularContraction B v ψ x - x,0) :=
  graph_offset_first _ S hs (fun _ _ => relative_graph_rotate B v ψ) x

end
end Entropy
