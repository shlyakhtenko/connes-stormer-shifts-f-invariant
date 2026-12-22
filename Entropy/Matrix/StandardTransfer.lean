import Entropy.Matrix.PhaseColumn
import Entropy.Matrix.TwoRowOrbit

namespace Entropy
open ClosedSubmodule Complex VonNeumannAlgebra WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (J : H →L[ℂ] K) (S : StandardSubspace H) (T : StandardSubspace K)

def preservesStandard : Prop :=
  (∀ x ∈ S.toClosedSubmodule, J x ∈ T.toClosedSubmodule) ∧
  (∀ y ∈ T.toClosedSubmodule, ContinuousLinearMap.adjoint J y ∈ S.toClosedSubmodule)

theorem standard_proj_intertwine (h : preservesStandard J S T) (x : H) :
    realProj T.toClosedSubmodule (J x) = J (realProj S.toClosedSubmodule x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h.1 _ (S.toClosedSubmodule.toSubmodule.starProjection_apply_mem x)) ?_
  intro y hy
  rw [← map_sub, inner_real_eq_re_inner, ← ContinuousLinearMap.adjoint_inner_right,
    ← inner_real_eq_re_inner]
  exact S.toClosedSubmodule.toSubmodule.starProjection_inner_eq_zero x _ (h.2 y hy)

theorem standard_offset_intertwine (h : preservesStandard J S T) (x : H) :
    tomitaOffset T (J x) = J (tomitaOffset S x) := by
  have he (W : StandardSubspace H) (z : H) :
      realProj W.toClosedSubmodule.mulI z = I • realProj W.toClosedSubmodule ((-I) • z) := by
    rw [← proj_rotate, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  have ht : realProj T.toClosedSubmodule.mulI (J x) =
      I • realProj T.toClosedSubmodule ((-I) • J x) := by
    rw [← proj_rotate, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  change realProj T.toClosedSubmodule (J x) + realProj T.toClosedSubmodule.mulI (J x) - J x =
    J (realProj S.toClosedSubmodule x + realProj S.toClosedSubmodule.mulI x - x)
  rw [ht, he, ← map_smul J, standard_proj_intertwine J S T h,
    standard_proj_intertwine J S T h, map_sub J, map_add J, map_smul J]

theorem standard_phase_intertwine [Nontrivial H] [Nontrivial K]
    (h : preservesStandard J S T) (t : ℝ) (x : H) :
    modularPhase T t (J x) = J (modularPhase S t x) :=
  modular_phase_intertwine S T J (standard_offset_intertwine J S T h) t x
end
end Entropy
