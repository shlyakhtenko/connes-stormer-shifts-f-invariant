import Entropy.Matrix.CommonOrbit

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (v : H)

def orbitAlgebra (N : VonNeumannAlgebra H) :=
  generatedVN (orbitCompress M v '' (N : Set (H →L[ℂ] H)))

theorem orbit_compress_mem {N : VonNeumannAlgebra H} {x : H →L[ℂ] H} (hx : x ∈ N) :
    orbitCompress M v x ∈ orbitAlgebra M v N :=
  subset_generatedVN _ ⟨x,hx,rfl⟩

theorem compressed_orbit_dense (N : VonNeumannAlgebra H)
    (hn : commonOrbit M v ≤ vectorOrbit N v) :
    DenseRange (fun x : N.toStarSubalgebra => orbitCompress M v x.val (orbitPoint M v)) := by
  intro y
  let R := (commonOrbit M v).orthogonalProjection
  have he : R y.val = y := Submodule.orthogonalProjection_mem_subspace_eq_self y
  rw [← he]
  have hy : y.val ∈ closure (Set.range (fun a : N.toStarSubalgebra => a.val v)) :=
    hn y.property
  refine closure_minimal (t := R ⁻¹' closure (Set.range
    (fun x : N.toStarSubalgebra => orbitCompress M v x.val (orbitPoint M v))))
    ?_ (isClosed_closure.preimage R.continuous) hy
  rintro _ ⟨x,rfl⟩
  exact subset_closure ⟨x,rfl⟩

theorem orbit_algebra_cyclic :
    DenseRange (fun x : (orbitAlgebra M v M).toStarSubalgebra => x.val (orbitPoint M v)) := by
  apply (compressed_orbit_dense M v M inf_le_left).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨_,orbit_compress_mem M v x.property⟩,rfl⟩

theorem orbit_algebra_separating :
    ∀ X ∈ orbitAlgebra M v M, X (orbitPoint M v) = 0 → X = 0 := by
  intro X hx he
  apply ContinuousLinearMap.ext
  intro y
  refine (compressed_orbit_dense M v M.commutant inf_le_right).induction_on
    (p := fun z => X z = 0) y (isClosed_eq X.continuous continuous_const) ?_
  intro b
  have hb : orbitCompress M v b.val ∈ operatorsCommutant
      (orbitCompress M v '' (M : Set (H →L[ℂ] H))) := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨orbit_compress_commute M v ha b.property,by
      rw [orbit_compress_star]
      exact orbit_compress_commute M v (M.toStarSubalgebra.star_mem' ha) b.property⟩
  rw [← ContinuousLinearMap.mul_apply,← mem_commutant_iff.mp hx _ hb,
    ContinuousLinearMap.mul_apply,he,map_zero]
end
end Entropy
