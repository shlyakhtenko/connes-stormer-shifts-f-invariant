import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Entropy.Matrix.RelativeCost
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace Entropy
open WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

def scaleSecond (r : ℝ) : (WithLp 2 (H × K)) →L[ℝ] (WithLp 2 (H × K)) :=
  (prodContinuousLinearEquiv 2 ℝ H K).symm.toContinuousLinearMap.comp
    ((fstL 2 ℝ H K).prod (r • sndL 2 ℝ H K))

variable (G : ClosedSubmodule ℝ (WithLp 2 (H × K)))

def scaledRelation (t : ℝ) : ClosedSubmodule ℝ (WithLp 2 (H × K)) :=
  G.comap (scaleSecond (Real.sqrt t)⁻¹)

omit [CompleteSpace H] [CompleteSpace K] in
theorem scale_graph_mem {t : ℝ} (ht : 0 < t) {x : H} {y : K}
    (h : toLp 2 (x,y) ∈ G) : toLp 2 (x,Real.sqrt t • y) ∈ scaledRelation G t := by
  change toLp 2 (x,(Real.sqrt t)⁻¹ • Real.sqrt t • y) ∈ G
  rwa [inv_smul_smul₀ (Real.sqrt_pos.mpr ht).ne']

def graphProjection (t : ℝ) (v : H) : (WithLp 2 (H × K)) :=
  (scaledRelation G t).toSubmodule.starProjection (toLp 2 (v,0))

def graphResolvent (t : ℝ) (v : H) : H := (graphProjection G t v).fst

def graphSecond (t : ℝ) (v : H) : K := (Real.sqrt t)⁻¹ • (graphProjection G t v).snd

theorem graph_resolvent_mem (t : ℝ) (v : H) :
    toLp 2 (graphResolvent G t v,graphSecond G t v) ∈ G :=
  (scaledRelation G t).toSubmodule.starProjection_apply_mem (toLp 2 (v,0))

theorem graph_projection_pair {t : ℝ} (ht : 0 < t) (v : H) :
    graphProjection G t v = toLp 2 (graphResolvent G t v,Real.sqrt t • graphSecond G t v) := by
  unfold graphSecond graphResolvent
  rw [smul_inv_smul₀ (Real.sqrt_pos.mpr ht).ne']
  rfl

theorem graph_variation {t : ℝ} (ht : 0 < t) (v : H) (a : H) (b : K)
    (h : toLp 2 (a,b) ∈ G) :
    ⟪v - graphResolvent G t v,a⟫_ℝ = t * ⟪graphSecond G t v,b⟫_ℝ := by
  have he : ⟪toLp 2 (v,(0:K)) - graphProjection G t v,toLp 2 (a,Real.sqrt t • b)⟫_ℝ = 0 :=
    (scaledRelation G t).toSubmodule.starProjection_inner_eq_zero _ _ (scale_graph_mem G ht h)
  rw [graph_projection_pair G ht] at he
  change ⟪v - graphResolvent G t v,a⟫_ℝ +
    ⟪(0:K) - Real.sqrt t • graphSecond G t v,Real.sqrt t • b⟫_ℝ = 0 at he
  rw [zero_sub,inner_neg_left,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,Real.mul_self_sqrt ht.le,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

end
end Entropy
