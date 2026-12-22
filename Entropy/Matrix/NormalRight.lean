import Entropy.Matrix.OppositeChart
import Entropy.Matrix.OppositeSites

namespace Entropy
open MulOpposite VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (K →L[ℂ] K))
  (m : ModularModel (vnData (normalClosure π)) K)
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (L →L[ℂ] L)) {Ω : L}
  (Z : NormalRealization (oppositeChart m π) Y m.ξ Ω)

def oppositeElement (a : (normalClosure π).toStarSubalgebra) :
    (normalClosure (oppositeChart m π)).toStarSubalgebra :=
  ⟨oppositeAction m a,(opposite_chart_closure m π _).mpr
    ((normalClosure π).toStarSubalgebra.star_mem' a.property)⟩

def normalRight : (normalClosure π).toStarSubalgebra →+ (L →L[ℂ] L) where
  toFun a := Z.act (oppositeElement π m a)
  map_zero' := by
    have h : oppositeElement π m 0 = 0 := Subtype.ext (map_zero (oppositeAction m))
    rw [h,map_zero]
  map_add' a b := by
    have h : oppositeElement π m (a+b) = oppositeElement π m a + oppositeElement π m b :=
      Subtype.ext (map_add (oppositeAction m) a b)
    rw [h,map_add]

theorem normalRight_local (a : T) :
    normalRight π m Y Z (normalInclusion π a) = Y (op a) := Z.local_eq (op a)

theorem normalRight_mul (a b : (normalClosure π).toStarSubalgebra) :
    normalRight π m Y Z (a*b) = normalRight π m Y Z b * normalRight π m Y Z a := by
  have h : oppositeElement π m (a*b) = oppositeElement π m b * oppositeElement π m a :=
    Subtype.ext (opposite_mul m a b)
  exact (congrArg Z.act h).trans (map_mul Z.act _ _)

theorem normalRight_star (a : (normalClosure π).toStarSubalgebra) :
    normalRight π m Y Z (star a) = star (normalRight π m Y Z a) := by
  have h : oppositeElement π m (star a) = star (oppositeElement π m a) :=
    Subtype.ext (opposite_star m a)
  exact (congrArg Z.act h).trans (map_star Z.act _)

theorem normalRight_norm (a : (normalClosure π).toStarSubalgebra) :
    ‖normalRight π m Y Z a‖ ≤ ‖a‖ := by
  have hn (v : K) : ‖m.J v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),m.anti,norm_sq_eq_re_inner (𝕜 := ℂ)]
  apply (NonUnitalStarAlgHom.norm_apply_le Z.act (oppositeElement π m a)).trans
  change ‖mirror m (star a.val)‖ ≤ ‖a.val‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [mirror_apply,hn]
  simpa only [norm_star,hn] using (star a.val).le_opNorm (m.J v)

end
end Entropy
