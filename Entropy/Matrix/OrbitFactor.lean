import Entropy.Matrix.OrbitAlgebra

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (v : H)

theorem orbit_compress_reducing {x : H →L[ℂ] H} (hx : x ∈ M)
    (he : Commute (orbitSupport M v) x) (z : commonOrbit M v) :
    (orbitCompress M v x z).val = x z.val := by
  rw [orbit_compress_apply M v hx,← ContinuousLinearMap.mul_apply,he.eq,
    ContinuousLinearMap.mul_apply,orbit_support_fixed]

theorem orbit_multiply_left {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M)
    (he : Commute (orbitSupport M v) x) :
    orbitCompress M v x * orbitCompress M v y = orbitCompress M v (x * y) := by
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  rw [ContinuousLinearMap.mul_apply,orbit_compress_reducing M v hx he,
    orbit_compress_apply M v hy,orbit_compress_apply M v (M.mul_mem hx hy),
    ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply x,← he.eq]
  rfl

theorem orbit_multiply_right {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M)
    (he : Commute (orbitSupport M v) y) :
    orbitCompress M v x * orbitCompress M v y = orbitCompress M v (x * y) := by
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  rw [ContinuousLinearMap.mul_apply,orbit_compress_apply M v hx,
    orbit_compress_reducing M v hy he,orbit_compress_apply M v (M.mul_mem hx hy)]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

def orbitChart (hm : ∀ X, f X ∈ M) (he : ∀ X, Commute (orbitSupport M v) (f X)) :
    Matrix I I ℂ →⋆ₐ[ℂ] (commonOrbit M v →L[ℂ] commonOrbit M v) where
  toFun X := orbitCompress M v (f X)
  map_one' := by rw [map_one,orbit_compress_one]
  map_zero' := by rw [map_zero,map_zero]
  map_add' X Y := by rw [map_add,map_add]
  map_mul' X Y := by rw [map_mul,orbit_multiply_left M v (hm X) (hm Y) (he X)]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one,map_smul,map_one,map_smul,orbit_compress_one,
    Algebra.algebraMap_eq_smul_one]
  map_star' X := by rw [map_star,orbit_compress_star]

theorem orbit_factor {A : VonNeumannAlgebra H} (hf : representsFactor A f)
    (hm : ∀ X, f X ∈ M) (he : ∀ X, Commute (orbitSupport M v) (f X)) :
    representsFactor (orbitAlgebra M v A) (orbitChart M v f hm he) := by
  let g := orbitChart M v f hm he
  have hl : orbitAlgebra M v A ≤ normalClosure (M := fullMatrix I) g := by
    apply generatedVN_le
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨X,rfl⟩ := (hf x).mp hx
    exact normalClosure_contains (M := fullMatrix I) g X
  intro x
  constructor
  · exact fun h => (finite_representation_closed (M := fullMatrix I) g x).mp (hl h)
  rintro ⟨X,rfl⟩
  exact orbit_compress_mem M v ((hf _).mpr ⟨X,rfl⟩)
end
end Entropy
