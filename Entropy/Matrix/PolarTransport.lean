import Entropy.Matrix.PolarProjection

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (U : H ≃ₗᵢ[ℂ] K) (S : StandardSubspace H) (T : StandardSubspace K)

theorem real_proj_transport (A : ClosedSubmodule ℝ H) (B : ClosedSubmodule ℝ K)
    (h : ∀ x, x ∈ A ↔ U x ∈ B) (x : H) :
    realProj B (U x) = U (realProj A x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (h _).mp (A.toSubmodule.starProjection_apply_mem x)
  intro v hv
  obtain ⟨w,rfl⟩ := U.surjective v
  rw [← map_sub,inner_real_eq_re_inner,U.inner_map_map]
  exact A.toSubmodule.starProjection_inner_eq_zero x w ((h w).mpr hv)

theorem difference_transport
    (h : ∀ x, x ∈ S.toClosedSubmodule ↔ U x ∈ T.toClosedSubmodule) (x : H) :
    tomitaDifference T (U x) = U (tomitaDifference S x) := by
  have hi (v : H) : v ∈ S.toClosedSubmodule.mulI ↔ U v ∈ T.toClosedSubmodule.mulI := by
    simp only [mem_mapEquiv_iff,scalarSMulCLE_symm_apply,Units.smul_def,h,map_smul]
  rw [tomitaDifference,tomitaDifference,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sub_apply,real_proj_transport U _ _ h,real_proj_transport U _ _ hi,map_sub]

theorem absolute_transport
    (h : ∀ x, x ∈ S.toClosedSubmodule ↔ U x ∈ T.toClosedSubmodule) (x : H) :
    tomitaAbsolute T (U x) = U (tomitaAbsolute S x) := by
  have he : U.conjStarAlgEquiv (tomitaSquare S) = tomitaSquare T := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := U.surjective v
    change U (tomitaSquare S (U.symm (U w))) = tomitaDifference T (tomitaDifference T (U w))
    rw [U.symm_apply_apply,difference_transport U S T h,difference_transport U S T h]
    rfl
  have hp : 0 ≤ U.conjStarAlgEquiv (tomitaAbsolute S) := by
    have hs : 0 ≤ tomitaAbsolute S := CFC.sqrt_nonneg _
    have hh : IsSelfAdjoint (CFC.sqrt (tomitaAbsolute S)) :=
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg _)).isSelfAdjoint
    have h' := star_mul_self_nonneg (U.conjStarAlgEquiv (CFC.sqrt (tomitaAbsolute S)))
    rwa [← map_star,hh.star_eq,← map_mul,CFC.sqrt_mul_sqrt_self _ hs] at h'
  have hr : tomitaAbsolute T = U.conjStarAlgEquiv (tomitaAbsolute S) := by
    apply CFC.sqrt_unique _ hp
    rw [← map_mul,tomitaAbsolute,CFC.sqrt_mul_sqrt_self _ (tomita_square_nonneg S),he]
  rw [hr]
  change U (tomitaAbsolute S (U.symm (U x))) = _
  rw [U.symm_apply_apply]

theorem polar_transport
    (h : ∀ x, x ∈ S.toClosedSubmodule ↔ U x ∈ T.toClosedSubmodule) (x : H) :
    polarJ T (U x) = U (polarJ S x) := by
  have hc := anti_continuous _ (polar_anti S)
  have hd := anti_continuous _ (polar_anti T)
  refine (difference_dense S).induction_on (p := fun v => polarJ T (U v) = U (polarJ S v)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [← difference_transport U S T h,polar_difference,polar_difference,absolute_transport U S T h]

end
end Entropy
