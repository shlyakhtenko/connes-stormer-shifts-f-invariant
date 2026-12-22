import Entropy.Matrix.PolarFixed
import Entropy.Matrix.GraphTest

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

variable {x : H}

theorem sympl_vector (hx : x ∈ (realOrbit M ξ).symplComp) {a : H →L[ℂ] H} (ha : a ∈ M) :
    ⟪a ξ,x⟫_ℂ = ⟪a x,ξ⟫_ℂ := by
  have h (y : selfAdjoint M.toStarSubalgebra) : ⟪y.val.val ξ,x⟫_ℂ = ⟪y.val.val x,ξ⟫_ℂ := by
    have he := mem_symplComp_iff.mp hx _ (real_orbit_mem M ξ y)
    have hs : star y.val.val = y.val.val := congrArg Subtype.val y.property.star_eq
    rw [← ContinuousLinearMap.adjoint_inner_right y.val.val x,← ContinuousLinearMap.star_eq_adjoint,hs,
      ← inner_conj_symm (𝕜 := ℂ) x (y.val.val ξ)]
    exact Complex.ext rfl (by rw [Complex.conj_im,he,neg_zero])
  let z : M.toStarSubalgebra := ⟨a,ha⟩
  have e := congrArg Subtype.val (realPart_add_I_smul_imaginaryPart z)
  change ⟪z.val ξ,x⟫_ℂ = ⟪z.val x,ξ⟫_ℂ
  rw [← e]
  change ⟪(realPart z).val.val ξ + Complex.I • (imaginaryPart z).val.val ξ,x⟫_ℂ =
    ⟪(realPart z).val.val x + Complex.I • (imaginaryPart z).val.val x,ξ⟫_ℂ
  rw [inner_add_left,inner_add_left,inner_smul_left,inner_smul_left,h,h]

theorem sympl_residual (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
    (hx : x ∈ (realOrbit M ξ).symplComp) (ho : x ∈ (realOrbit M.commutant ξ)ᗮ) : x = 0 := by
  let D := graphSpace M ξ x
  let y := graphTest M ξ x
  let p := D.starProjection (oneSlot true ξ)
  have hm : y ∈ M.commutant := graph_test_mem M ξ x
  have hmem : y + star y ∈ M.commutant :=
    M.commutant.toStarSubalgebra.add_mem hm (M.commutant.toStarSubalgebra.star_mem' hm)
  have hs : IsSelfAdjoint (y + star y) := by simp [IsSelfAdjoint,add_comm]
  have he : ⟪(y + star y) ξ,x⟫_ℝ = 0 :=
    (ClosedSubmodule.mem_orthogonal _ _).mp ho _
      (real_orbit_mem M.commutant ξ ⟨⟨_,hmem⟩,Subtype.ext hs.star_eq⟩)
  have hp : ⟪p false,x⟫_ℂ = ⟪p true,ξ⟫_ℂ :=
    graph_transfer M ξ x (fun u v => ⟪u,x⟫_ℂ = ⟪v,ξ⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ => sympl_vector M ξ hx) _
      (D.starProjection_apply_mem _)
  have hq : star y ξ = p false := graph_adjoint M ξ x ξ
  have ht : (⟪p true,ξ⟫_ℂ).re = ‖p‖^2 := graph_second M ξ x ξ
  have hn : 0 ≤ (⟪y ξ,x⟫_ℂ).re := graph_test_pos M ξ x
  rw [inner_real_eq_re_inner,ContinuousLinearMap.add_apply,inner_add_left,hq,hp,Complex.add_re,ht] at he
  have hz : p = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg p])
  apply ext_inner_left ℂ
  intro w
  refine hc.induction_on (p := fun v => ⟪v,x⟫_ℂ = ⟪v,(0:H)⟫_ℂ) w
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  have hv : graphPair (a.val ξ) (a.val x) ∈ D := by
    apply Submodule.le_topologicalClosure
    refine ⟨a,?_⟩
    change amplify a.val (graphPair ξ x) = _
    ext i
    cases i <;> simp [graphPair,slot_apply,amplify]
  have hzero : ⟪oneSlot true ξ - p,graphPair (a.val ξ) (a.val x)⟫_ℂ = 0 :=
    D.starProjection_inner_eq_zero _ _ hv
  rw [hz,sub_zero,slot_pair_left] at hzero
  rw [sympl_vector M ξ hx a.property,inner_zero_right,inner_eq_zero_symm]
  simpa [graphPair,slot_apply] using hzero

theorem commutant_orbit_eq (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ)) :
    realOrbit M.commutant ξ = (realOrbit M ξ).symplComp := by
  let D := realOrbit M.commutant ξ
  let K := (realOrbit M ξ).symplComp
  have h : D ≤ K := by
    intro z hz
    refine closure_minimal (s := Set.range (realOrbitMap M.commutant ξ))
      (t := (K : Set H)) ?_ K.isClosed hz
    rintro _ ⟨b,rfl⟩
    exact mem_symplComp_iff.mpr fun _ hy => real_orbit_im M ξ hy b
  refine le_antisymm h ?_
  intro z hz
  have hp : realProj D z ∈ D := D.toSubmodule.starProjection_apply_mem z
  have he := sympl_residual M ξ hc (x := z - realProj D z)
    (K.toSubmodule.sub_mem hz (h hp)) (D.toSubmodule.sub_starProjection_mem_orthogonal z)
  exact (sub_eq_zero.mp he).symm ▸ hp

theorem polar_real_commutant (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
    (hs : ∀ a ∈ M, a ξ = 0 → a = 0) (v : H) :
    polarJ (orbitStandard M ξ hc hs) v ∈ realOrbit M.commutant ξ ↔ v ∈ realOrbit M ξ := by
  rw [commutant_orbit_eq M ξ hc]
  exact polar_sympl (orbitStandard M ξ hc hs) v

end
end Entropy
