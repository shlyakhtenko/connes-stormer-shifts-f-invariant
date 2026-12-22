import Entropy.Matrix.ModuleVariationalOrbit
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (A : VonNeumannAlgebra H) (M : VonNeumannAlgebra K) (j : H →ₗᵢ[ℂ] K)

theorem module_restrict_commutant
    (hi : ∀ x ∈ A, ∃ y ∈ M, ∀ a, y (j a) = j (x a))
    {y : K →L[ℂ] K} (hy : y ∈ M.commutant)
    (hl : ∀ z ∈ j.range, y z ∈ j.range) :
    ∃ x : A.commutant.toStarSubalgebra, ∀ a, y (j a) = j (x.val a) := by
  let x := j.toContinuousLinearMap.adjoint.comp (y.comp j.toContinuousLinearMap)
  have hx (a : H) : y (j a) = j (x a) := by
    obtain ⟨b,hb⟩ := hl _ (show j a ∈ j.range from ⟨a,rfl⟩)
    change j b = y (j a) at hb
    have hh : x a = b := by
      apply ext_inner_left ℂ
      intro c
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
      change ⟪j c,y (j a)⟫_ℂ = _
      rw [← hb,j.inner_map_map]
    rw [hh,hb]
  refine ⟨⟨x,mem_commutant_iff.mpr ?_⟩,hx⟩
  intro b hb
  obtain ⟨z,hz,he⟩ := hi b hb
  apply ContinuousLinearMap.ext
  intro a
  apply j.injective
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← he,← hx,← hx,← he]
  exact DFunLike.congr_fun (mem_commutant_iff.mp hy z hz) _

theorem module_label_range {J : Type} {I : J → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (Q : ∀ k, LabelPartition (I k) (operatorData K))
    (D : VonNeumannAlgebra K) (hq : sSup (range (fun k => partitionAlgebra (Q k))) = D)
    (hr : ∀ k i z, projectionAtom (Q k) i (j z) ∈ j.range)
    (x : K →L[ℂ] K) (hx : x ∈ D) (z : K) (hz : z ∈ j.range) : x z ∈ j.range := by
  let L := j.range
  letI : CompleteSpace L := j.isometry.isClosedEmbedding.isClosed_range.isComplete.completeSpace_coe
  have hp : L.starProjection ∈ D.commutant := by
    apply (partition_commutant Q D hq _).mpr
    intro k i
    have h (w) (hw : w ∈ L) : projectionAtom (Q k) i w ∈ L := by
      obtain ⟨a,rfl⟩ := hw
      exact hr _ _ a
    apply ContinuousLinearMap.ext
    intro w
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact h _ (L.starProjection_apply_mem w)
    intro b hb
    change ⟪projectionAtom (Q k) i w - projectionAtom (Q k) i (L.starProjection w),b⟫_ℂ = 0
    rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      projection_adjoint]
    exact L.starProjection_inner_eq_zero _ _ (h b hb)
  apply Submodule.starProjection_eq_self_iff.mp
  have h := DFunLike.congr_fun (mem_commutant_iff.mp hp x hx) z
  change x (L.starProjection z) = L.starProjection (x z) at h
  rwa [Submodule.starProjection_eq_self_iff.mpr hz,eq_comm] at h
end
end Entropy
