import Entropy.Matrix.OrbitAlgebra

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (v : H)

variable {N : VonNeumannAlgebra H} (hn : N ≤ M) (hp : orbitSupport M v ∈ N)

def orbitTests (hn : N ≤ M) (hp : orbitSupport M v ∈ N) :
    StarSubalgebra ℂ (commonOrbit M v →L[ℂ] commonOrbit M v) where
  carrier := orbitCompress M v '' (N : Set (H →L[ℂ] H))
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,N.add_mem hx hy,map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,N.mul_mem (N.mul_mem hx hp) hy,(orbit_compress_mul M v (hn hx) (hn hy)).symm⟩
  algebraMap_mem' := by
    intro c
    refine ⟨_,N.toStarSubalgebra.smul_mem N.one_mem c,?_⟩
    rw [map_smul,orbit_compress_one,Algebra.algebraMap_eq_smul_one]
  star_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,N.toStarSubalgebra.star_mem' hx,(orbit_compress_star M v x).symm⟩

theorem tests_generated_le (U : StarSubalgebra ℂ (H →L[ℂ] H)) :
    generatedVN (U : Set (H →L[ℂ] H)) ≤ normalClosure (normClosedRep U) := by
  apply generatedVN_le
  intro X hX
  exact normalClosure_contains (normClosedRep U)
    (⟨X,StarSubalgebra.le_topologicalClosure U hX⟩ : U.topologicalClosure)

include hn hp in
theorem orbit_tests_le :
    orbitAlgebra M v N ≤ normalClosure (normClosedRep (orbitTests M v hn hp)) := by
  exact tests_generated_le (orbitTests M v hn hp)

theorem orbit_algebra_mono {B : VonNeumannAlgebra H} (h : N ≤ B) :
    orbitAlgebra M v N ≤ orbitAlgebra M v B := by
  apply generatedVN_le
  rintro _ ⟨x,hx,rfl⟩
  exact orbit_compress_mem M v (h hx)
end
end Entropy
