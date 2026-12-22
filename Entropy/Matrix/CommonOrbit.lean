import Entropy.Matrix.MixtureChain

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (v : H)

def commonOrbit := vectorOrbit M v ⊓ vectorOrbit M.commutant v

instance commonOrbitComplete : CompleteSpace (commonOrbit M v) :=
  (show IsClosed (commonOrbit M v : Set H) from by
    have hh (N : VonNeumannAlgebra H) : IsClosed (vectorOrbit N v : Set H) := by
      unfold vectorOrbit
      exact Submodule.isClosed_topologicalClosure _
    exact (hh M).inter (hh M.commutant)).completeSpace_coe

def orbitPoint : commonOrbit M v := ⟨v,orbit_self v M,orbit_self v M.commutant⟩

def orbitCompress : (H →L[ℂ] H) →ₗ[ℂ] (commonOrbit M v →L[ℂ] commonOrbit M v) where
  toFun x := (commonOrbit M v).orthogonalProjection.comp (x.comp (commonOrbit M v).subtypeL)
  map_add' x y := by
    apply ContinuousLinearMap.ext
    intro z
    simp
  map_smul' c x := by
    apply ContinuousLinearMap.ext
    intro z
    simp

def orbitSupport := (vectorOrbit M.commutant v).starProjection

theorem orbit_support_mem : orbitSupport M v ∈ M := by
  apply (commutant_commutant M).le
  have hh := orbit_complement_mem v M.commutant
  simpa only [sub_sub_cancel] using
    M.commutant.commutant.toStarSubalgebra.sub_mem M.commutant.commutant.one_mem hh

theorem orbit_support_fixed (x : commonOrbit M v) : orbitSupport M v x.val = x.val :=
  Submodule.starProjection_eq_self_iff.mpr x.property.2

theorem orbit_compress_apply {x : H →L[ℂ] H} (hx : x ∈ M) (y : commonOrbit M v) :
    (orbitCompress M v x y).val = orbitSupport M v (x y.val) := by
  change (commonOrbit M v).starProjection (x y.val) = _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨orbit_invariant v (orbit_support_mem M v) (orbit_invariant v hx y.property.1),
      Submodule.starProjection_apply_mem _ _⟩ ?_
  exact fun z hz => (vectorOrbit M.commutant v).starProjection_inner_eq_zero _ z hz.2

theorem orbit_compress_star (x : H →L[ℂ] H) :
    star (orbitCompress M v x) = orbitCompress M v (star x) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_right ℂ
  intro z
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  change ⟪y,(commonOrbit M v).orthogonalProjection (x z.val)⟫_ℂ =
    ⟪(commonOrbit M v).orthogonalProjection (star x y.val),z⟫_ℂ
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left,
    Submodule.inner_orthogonalProjection_eq_of_mem_right,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

theorem orbit_compress_one : orbitCompress M v 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  exact Submodule.orthogonalProjection_mem_subspace_eq_self z

theorem orbit_compress_mul {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    orbitCompress M v x * orbitCompress M v y =
      orbitCompress M v (x * orbitSupport M v * y) := by
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  rw [ContinuousLinearMap.mul_apply,orbit_compress_apply M v hx,orbit_compress_apply M v hy,
    orbit_compress_apply M v (M.mul_mem (M.mul_mem hx (orbit_support_mem M v)) hy)]
  rfl

theorem orbit_other_mem : (vectorOrbit M v).starProjection ∈ M.commutant := by
  simpa only [sub_sub_cancel] using
    M.commutant.toStarSubalgebra.sub_mem M.commutant.one_mem (orbit_complement_mem v M)

theorem orbit_compress_other {y : H →L[ℂ] H} (hy : y ∈ M.commutant) (z : commonOrbit M v) :
    (orbitCompress M v y z).val = (vectorOrbit M v).starProjection (y z.val) := by
  change (commonOrbit M v).starProjection (y z.val) = _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨Submodule.starProjection_apply_mem _ _,
      orbit_invariant v (orbit_other_mem M v) (orbit_invariant v hy z.property.2)⟩ ?_
  exact fun u hu => (vectorOrbit M v).starProjection_inner_eq_zero _ u hu.1

theorem orbit_compress_commute {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M.commutant) :
    orbitCompress M v x * orbitCompress M v y = orbitCompress M v y * orbitCompress M v x := by
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,orbit_compress_apply M v hx,
    orbit_compress_other M v hy,orbit_compress_other M v hy,orbit_compress_apply M v hx]
  have he {a b : H →L[ℂ] H} (ha : a ∈ M) (hb : b ∈ M.commutant) (w : H) :
      a (b w) = b (a w) := DFunLike.congr_fun (mem_commutant_iff.mp hb _ ha) w
  rw [he hx (orbit_other_mem M v),he hx hy,he (orbit_support_mem M v) (orbit_other_mem M v),
    he (orbit_support_mem M v) hy]
end
end Entropy
