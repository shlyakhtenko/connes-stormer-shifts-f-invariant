import Entropy.Matrix.OrbitFactor
import Entropy.Matrix.OrbitTests

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (v : H)

variable {A N : VonNeumannAlgebra H} (ha : A ≤ M) (hn : N ≤ M) (h : A ≤ N.commutant)
    (he : ∀ x ∈ A, Commute (orbitSupport M v) x)

include ha hn h he in
theorem orbit_algebra_commutant : orbitAlgebra M v A ≤ (orbitAlgebra M v N).commutant := by
  apply generatedVN_le
  rintro _ ⟨x,hx,rfl⟩
  have ht {a : H →L[ℂ] H} (ha' : a ∈ A) {y : H →L[ℂ] H} (hy : y ∈ N) :
      orbitCompress M v y * orbitCompress M v a = orbitCompress M v a * orbitCompress M v y := by
    rw [orbit_multiply_right M v (hn hy) (ha ha') (he a ha'),
      orbit_multiply_left M v (ha ha') (hn hy) (he a ha'),mem_commutant_iff.mp (h ha') _ hy]
  apply mem_commutant_iff.mpr
  intro y hy
  apply Eq.symm
  apply mem_commutant_iff.mp hy
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨ht hx hb,by rw [orbit_compress_star]; exact ht hx (N.toStarSubalgebra.star_mem' hb)⟩

include ha hn h he in
theorem orbit_join {I : Type} [Fintype I] [DecidableEq I]
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hf : representsFactor A f) :
    orbitAlgebra M v (A ⊔ N) = orbitAlgebra M v A ⊔ orbitAlgebra M v N := by
  refine le_antisymm ?_ (sup_le (orbit_algebra_mono M v le_sup_left)
    (orbit_algebra_mono M v le_sup_right))
  apply generatedVN_le
  rintro _ ⟨x,hx,rfl⟩
  let U := orbitAlgebra M v A ⊔ orbitAlgebra M v N
  change orbitCompress M v x ∈ U
  rw [← site_reconstruct f x,map_sum]
  apply U.toStarSubalgebra.sum_mem
  intro i _
  rw [map_sum]
  apply U.toStarSubalgebra.sum_mem
  intro k _
  have hu := unit_mem_factor f hf i k
  have hb := entry_mem_conditioning f hf h i k x hx
  rw [← orbit_multiply_left M v (ha hu) (hn hb) (he _ hu)]
  exact U.mul_mem ((show orbitAlgebra M v A ≤ U from le_sup_left) (orbit_compress_mem M v hu))
    ((show orbitAlgebra M v N ≤ U from le_sup_right) (orbit_compress_mem M v hb))
end
end Entropy
